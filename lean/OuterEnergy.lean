import HopfEnergy
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def criticalChartX (b u v : ℝ) := Sx b+u-Real.sqrt (b-1)*v
def criticalChartY (b u : ℝ) := Sy b+u
def criticalScaledU (a b A u v : ℝ) := Real.sqrt (b-1)*g (criticalChartX b u v) (criticalChartY b u)
def criticalScaledV (a b A u v : ℝ) :=
  g (criticalChartX b u v) (criticalChartY b u) -
    f a b A (criticalChartX b u v) (criticalChartY b u)

theorem critical_chart_matches (a b u v : ℝ) (ha : 1<a) (hb : a<b) :
    criticalScaledU a b (hopfValue a b) u v = hopfFieldU (hpCoef b) u v ∧
    criticalScaledV a b (hopfValue a b) u v =
      hopfFieldV (hqCoef a b) (hrCoef a b) (hsCoef a b) u v := by
  have hR : 0<b-1 := sub_pos.mpr (lt_trans ha hb)
  have hd : 0<b-a := sub_pos.mpr hb
  have hs : Real.sqrt (b-1)^2=b-1 := Real.sq_sqrt (le_of_lt hR)
  obtain ⟨h1,h2⟩ := focus_chart a b (hopfValue a b) u (-Real.sqrt (b-1)*v) (lt_trans ha hb)
  have hx : Sx b+u+(-Real.sqrt (b-1)*v)=criticalChartX b u v := by unfold criticalChartX; ring
  rw [hx] at h1 h2
  change g (criticalChartX b u v) (criticalChartY b u) = _ at h1
  change f a b (hopfValue a b) (criticalChartX b u v) (criticalChartY b u) -
    g (criticalChartX b u v) (criticalChartY b u) = _ at h2
  constructor
  · unfold criticalScaledU
    rw [h1]
    unfold hopfFieldU hpCoef Sy
    field_simp [ne_of_gt hR]
    ring_nf
    rw [show Real.sqrt (-1+b)^2=b-1 by rw [show -1+b=b-1 by ring]; exact hs]
    ring
  · unfold criticalScaledV
    rw [← neg_sub, h2]
    unfold hopfFieldV hqCoef hrCoef hsCoef hopfValue Sy
    field_simp [ne_of_gt hR,ne_of_gt hd]
    ring_nf
    rw [show Real.sqrt (-1+b)^2=b-1 by rw [show -1+b=b-1 by ring]; exact hs]
    ring

def criticalEnergy (a b : ℝ) (z : ℝ×ℝ) :=
    hopfEnergy (hpCoef b) (hqCoef a b) (hrCoef a b) (hsCoef a b) z.1 z.2

def criticalEnergySlope (a b A : ℝ) (z : ℝ×ℝ) :=
    let p := hpCoef b
    let q := hqCoef a b
    let r := hrCoef a b
    let s := hsCoef a b
    let u := z.1
    let v := z.2
    (2*u+H3u p q s u v+H4u p q r s u v)*criticalScaledU a b A u v+
      (2*v+H3v r s u v+H4v p q r s u v)*criticalScaledV a b A u v

theorem critical_energy_cont (a b : ℝ) : Continuous (criticalEnergy a b) := by
  unfold criticalEnergy hopfEnergy H2 H3 H4
  fun_prop

theorem critical_slope_cont (a b : ℝ) :
    Continuous (fun z : (ℝ×ℝ)×ℝ=>criticalEnergySlope a b z.2 z.1) := by
  unfold criticalEnergySlope H3u H3v H4u H4v criticalScaledU criticalScaledV criticalChartX criticalChartY f g
  fun_prop

theorem actual_hopf_local_energy (a b : ℝ) (ha : 1<a) (hb : a<b) :
    ∃ ε>0, ∀ z : ℝ×ℝ, z≠0 → ‖z‖<ε →
      0<criticalEnergy a b z ∧ criticalEnergySlope a b (hopfValue a b) z<0 := by
  obtain ⟨ε,hε,hd⟩ := hopf_energy_local_dissipation
    (hpCoef b) (hqCoef a b) (hrCoef a b) (hsCoef a b)
    (actual_quartic_coefficient_neg a b ha hb)
  refine ⟨ε,hε,?_⟩
  intro z hz hnorm
  have h := hd z hz hnorm
  refine ⟨h.1,?_⟩
  obtain ⟨h1,h2⟩ := critical_chart_matches a b z.1 z.2 ha hb
  unfold criticalEnergySlope
  dsimp
  rw [h1,h2]
  exact h.2

theorem outer_energy_level (a b Rcap : ℝ) (ha : 1<a) (hb : a<b) (hcap : 0<Rcap) :
    ∃ R>0, R<Rcap ∧ ∃ c>0, ∃ δ>0,
      (∀ z : ℝ×ℝ, ‖z‖=R → c<criticalEnergy a b z) ∧
      (∀ z : ℝ×ℝ, ‖z‖≤R → criticalEnergy a b z=c →
        ∀ A, |A-hopfValue a b|<δ → criticalEnergySlope a b A z<0) ∧
      ∃ z : ℝ×ℝ, ‖z‖<R ∧ criticalEnergy a b z=c := by
  obtain ⟨ε,hε,hd⟩ := actual_hopf_local_energy a b ha hb
  let R := min ε Rcap / 2
  have hR : 0<R := div_pos (lt_min hε hcap) (by norm_num)
  have hRε : R<ε := by dsimp [R]; linarith [min_le_left ε Rcap]
  have hRcap : R<Rcap := by dsimp [R]; linarith [min_le_right ε Rcap]
  let K := Metric.sphere (0:ℝ×ℝ) R
  have hK : IsCompact K := isCompact_sphere _ _
  have hkne : K.Nonempty := by
    refine ⟨(R,0),?_⟩
    unfold K
    rw [Metric.mem_sphere,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hR,norm_zero,max_eq_left (le_of_lt hR)]
  obtain ⟨z0,hz0,hmin⟩ := hK.exists_isMinOn hkne (critical_energy_cont a b).continuousOn
  have hz0norm : ‖z0‖=R := by
    have h : z0∈Metric.sphere (0:ℝ×ℝ) R := hz0
    rwa [Metric.mem_sphere,dist_zero_right] at h
  have hz0ne : z0≠0 := by intro h; rw [h,norm_zero] at hz0norm; linarith
  have hzpos := (hd z0 hz0ne (hz0norm ▸ hRε)).1
  let c := criticalEnergy a b z0/2
  have hc : 0<c := by dsimp [c]; linarith
  have houter : ∀ z : ℝ×ℝ, ‖z‖=R → c<criticalEnergy a b z := by
    intro z hz
    have hzk : z∈K := by unfold K; rwa [Metric.mem_sphere,dist_zero_right]
    have hh : criticalEnergy a b z0≤criticalEnergy a b z := hmin hzk
    dsimp [c]; linarith
  let S := Metric.closedBall (0:ℝ×ℝ) R ∩ {z : ℝ×ℝ | criticalEnergy a b z=c}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_eq (critical_energy_cont a b) continuous_const)
  let O := {z : (ℝ×ℝ)×ℝ | criticalEnergySlope a b z.2 z.1<0}
  have hO : IsOpen O := isOpen_Iio.preimage (critical_slope_cont a b)
  have h0 : criticalEnergy a b 0=0 := by
    unfold criticalEnergy hopfEnergy H2 H3 H4
    simp
  have hsub : S ×ˢ ({hopfValue a b}:Set ℝ) ⊆ O := by
    intro z hz
    have hn : z.1≠0 := by
      intro h
      have hh : criticalEnergy a b z.1=c := hz.1.2
      rw [h,h0] at hh
      linarith
    have hnR : ‖z.1‖≤R := by
      have hh : z.1∈Metric.closedBall (0:ℝ×ℝ) R := hz.1.1
      rwa [Metric.mem_closedBall,dist_zero_right] at hh
    have hA : z.2=hopfValue a b := hz.2
    change criticalEnergySlope a b z.2 z.1<0
    rw [hA]
    exact (hd z.1 hn (hnR.trans_lt hRε)).2
  obtain ⟨W,V,hWo,hVo,hSW,hV,hWV⟩ := generalized_tube_lemma hS isCompact_singleton hO hsub
  have hvn : V∈𝓝 (hopfValue a b) := hVo.mem_nhds (hV (by simp))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hvn
  refine ⟨R,hR,hRcap,c,hc,δ,hδ,houter,?_,?_⟩
  · intro z hz hzc A hA
    have hzs : z∈S := ⟨by rwa [Metric.mem_closedBall,dist_zero_right],hzc⟩
    have hAV : A∈V := hball (by rwa [Metric.mem_ball,Real.dist_eq])
    exact hWV (show (z,A)∈W ×ˢ V from ⟨hSW hzs,hAV⟩)
  · let u := fun t : ℝ => criticalEnergy a b (t • z0)
    have huc : Continuous u := (critical_energy_cont a b).comp (by fun_prop)
    have hstart : u 0 ≤ c := by unfold u; simp [h0,le_of_lt hc]
    have hend : c≤u 1 := by unfold u; simp [c]; linarith
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (zero_le_one' ℝ) huc.continuousOn ⟨hstart,hend⟩
    refine ⟨t•z0,?_,he⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,hz0norm]
    have ht' : t<1 := lt_of_le_of_ne ht.2 (by
      intro h
      rw [h] at he
      unfold u at he
      simp [c] at he
      linarith)
    nlinarith [mul_pos (sub_pos.mpr ht') hR]

#print axioms critical_chart_matches
#print axioms actual_hopf_local_energy
#print axioms outer_energy_level
end
end SevenHomoclinic

