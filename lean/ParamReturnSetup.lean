import RotationCorrection
open Set Filter Metric
open scoped Topology
namespace SevenHomoclinic
noncomputable section

def ReturnSetup.parV {a b : ℝ} (S : ReturnSetup a b) (h : ℝ) :=
  (S.C.P.B (S.A+h)).flow S.z
def ReturnSetup.parTime {a b : ℝ} (S : ReturnSetup a b) (h : ℝ) :=
  S.C.totalTime (S.A+h,S.y)

theorem par_good_eventually {a b : ℝ} (S : ReturnSetup a b) :
    ∀ᶠ h in 𝓝 (0:ℝ),(S.A+h,S.y)∈S.C.R.U := by
  have hc : Continuous (fun h : ℝ=>(S.A+h,S.y)) := (continuous_const.add continuous_id).prodMk continuous_const
  have hc0 : ContinuousAt (fun h : ℝ=>(S.A+h,S.y)) 0 := hc.continuousAt
  have hn := S.C.openU.mem_nhds S.qmem
  exact hc0 (by simpa using hn)

theorem par_time_tendsto {a b : ℝ} (S : ReturnSetup a b) :
    Tendsto S.parTime (𝓝 (0:ℝ)) (𝓝 S.T) := by
  have hc : Continuous (fun h : ℝ=>(S.A+h,S.y)) := (continuous_const.add continuous_id).prodMk continuous_const
  have hc0 : Tendsto (fun h : ℝ=>(S.A+h,S.y)) (𝓝 0) (𝓝 (S.A,S.y)) := by
    simpa using (hc.continuousAt (x:=0)).tendsto
  have h := (totalTime_contAt S.C (S.A,S.y) S.qmem).tendsto.comp hc0
  simpa [ReturnSetup.parTime,ReturnSetup.T,totalTime_eq S.C _ S.qmem,Function.comp_def] using h

theorem par_time_mem {a b : ℝ} (S : ReturnSetup a b) (h : ℝ) (hg : (S.A+h,S.y)∈S.C.R.U) :
    S.parTime h∈Ioo S.C.R.lo S.C.R.hi := by
  unfold ReturnSetup.parTime
  rw [totalTime_eq S.C _ hg]
  exact return_time_mem S.C.R _

theorem par_near_original {a b : ℝ} (S : ReturnSetup a b) (h : ℝ) (hg : (S.A+h,S.y)∈S.C.R.U)
    (t : ℝ) (ht : t∈Icc 0 S.C.R.hi) :
    HasDerivAt (S.parV h) (normalField a b (S.A+h) (S.parV h t)) t := by
  have he : (S.C.P.B (S.A+h)).F (S.parV h t)=normalField a b (S.A+h) (S.parV h t) :=
    S.C.fieldPath _ hg t ht
  rw [←he]
  exact flow_deriv _ _ _

theorem par_near_gap {a b : ℝ} (S : ReturnSetup a b) (h : ℝ) (hg : (S.A+h,S.y)∈S.C.R.U) :
    heightGap (S.parV h (S.parTime h))=0 := by
  have hh := return_time_zero S.C.R ⟨(S.A+h,S.y),hg⟩
  rw [S.C.returnGap] at hh
  unfold ReturnSetup.parTime
  rw [totalTime_eq S.C _ hg]
  exact hh

theorem par_flow_close {a b : ℝ} (S : ReturnSetup a b) :
    ∃ K≥0,∀ h t,t∈Icc 0 S.C.R.hi→‖S.parV h t-S.u t‖≤K*|h| := by
  let L := (S.B.L:ℝ)
  let K := S.C.P.K
  have hL : 0≤L := S.B.L.coe_nonneg
  have hK : 0≤K := S.C.P.Knonneg
  have hhi : 0<S.C.R.hi := S.C.loPos.trans S.C.R.order
  have hh (h t : ℝ) (ht : 0≤t) :
      ‖S.parV h t-S.u t‖≤gronwallBound 0 S.B.L (K*|h|) t := by
    have he (s : ℝ) :
        dist ((S.C.P.B (S.A+h)).F (S.parV h s)) (S.B.F (S.parV h s))≤K*|h| := by
      have hh := S.C.P.error (S.A+h) S.A (S.parV h s)
      rwa [show S.A+h-S.A=h by ring] at hh
    have hb := approx_flow_bound S.B (S.parV h)
      (fun s=>(S.C.P.B (S.A+h)).F (S.parV h s)) S.z
      (fun s=>flow_deriv _ _ _) (K*|h|) he t ht
    have h0 : S.parV h 0=S.z := flow_zero _ _
    rwa [h0,dist_self,dist_eq_norm] at hb
  by_cases hL0 : L=0
  · refine ⟨K*S.C.R.hi,mul_nonneg hK hhi.le,?_⟩
    intro h t ht
    have hb := hh h t ht.1
    change ‖S.parV h t-S.u t‖≤gronwallBound 0 L (K*|h|) t at hb
    rw [hL0,gronwallBound_K0] at hb
    dsimp only at hb
    rw [zero_add] at hb
    exact hb.trans (calc
      K*|h| * t ≤ K*|h| * S.C.R.hi := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hK (abs_nonneg _))
      _ = _ := by ring)
  · refine ⟨K/L*Real.exp (L*S.C.R.hi),by positivity,?_⟩
    intro h t ht
    have hb := hh h t ht.1
    change ‖S.parV h t-S.u t‖≤gronwallBound 0 L (K*|h|) t at hb
    rw [gronwallBound_of_K_ne_0 hL0] at hb
    dsimp only at hb
    rw [zero_mul,zero_add] at hb
    have hLp : 0<L := lt_of_le_of_ne hL (Ne.symm hL0)
    have hE : Real.exp (L*t)-1≤Real.exp (L*S.C.R.hi) :=
      (sub_le_self _ (by norm_num)).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL))
    refine hb.trans ?_
    calc
      K*|h|/L*(Real.exp (L*t)-1) ≤ K*|h|/L*Real.exp (L*S.C.R.hi) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by ring

theorem par_time_shift_bound {a b : ℝ} (S : ReturnSetup a b) :
    ∃ K>0,∀ᶠ h in 𝓝 (0:ℝ),|S.parTime h-S.T|≤K*|h| := by
  obtain ⟨C,hC,hflow⟩ := par_flow_close S
  let F := fun t=>heightGap (S.u t)
  let D := fun t=>(S.B.F (S.u t)).1-(S.B.F (S.u t)).2
  have hD (t : ℝ) : HasDerivAt F (D t) t := by
    have hx : HasDerivAt (fun t=>(S.u t).1) (S.B.F (S.u t)).1 t := (flow_deriv S.B S.z t).fst
    have hy : HasDerivAt (fun t=>(S.u t).2) (S.B.F (S.u t)).2 t := (flow_deriv S.B S.z t).snd
    exact (hx.sub hy).sub_const 1
  have hDc : Continuous D :=
    ((S.B.lip.continuous.comp (flow_continuous_time S.B S.z)).fst).sub
      ((S.B.lip.continuous.comp (flow_continuous_time S.B S.z)).snd)
  have hT := setup_T_mem S
  have hTpos := S.C.loPos.trans hT.1
  have hDT : D S.T=S.lam := by
    unfold D ReturnSetup.lam ReturnSetup.vel
    rw [setup_base_original S _ ⟨le_of_lt hTpos,le_of_lt hT.2⟩,setup_base_return]
  have hm : 0<S.lam/2 := div_pos (setup_lam_pos S) (by norm_num)
  have hpos : S.lam/2<D S.T := by rw [hDT]; linarith [setup_lam_pos S]
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp (hDc.continuousAt (Ioi_mem_nhds hpos))
  let K := 2*(C+1)/(S.lam/2)
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [(par_time_tendsto S).eventually (Metric.ball_mem_nhds S.T hη),par_good_eventually S] with h hh hg
  have hτ := par_time_mem S h hg
  have hτpos := S.C.loPos.trans hτ.1
  have hnear : |S.parTime h-S.T|<η := by simpa [Metric.mem_ball,Real.dist_eq] using hh
  have hlower (q : ℝ) (hq : q∈Icc (min S.T (S.parTime h)) (max S.T (S.parTime h))) :
      S.lam/2≤deriv F q := by
    rw [(hD q).deriv]
    apply le_of_lt
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    rw [abs_lt] at hnear
    have hq1 := hq.1
    have hq2 := hq.2
    rw [min_le_iff] at hq1
    rw [le_max_iff] at hq2
    rcases hq1 with hl|hl <;> rcases hq2 with hu|hu <;> constructor <;> linarith
  have hdist := derivative_height_lower F S.T (S.parTime h) _ hm (fun q _=>by rw [(hD q).deriv]; exact hD q) hlower
  have hbase0 : F S.T=0 := by unfold F; rw [setup_base_return]; unfold ReturnSetup.z sectionPoint heightGap; ring
  rw [hbase0,sub_zero] at hdist
  have hgap := par_near_gap S h hg
  have hLip := heightGap_lipschitz (S.u (S.parTime h)) (S.parV h (S.parTime h))
  rw [hgap,sub_zero,dist_comm,dist_eq_norm] at hLip
  have hclose := hflow h (S.parTime h) ⟨le_of_lt hτpos,le_of_lt hτ.2⟩
  have hb := hdist.trans (hLip.trans (mul_le_mul_of_nonneg_left hclose (by norm_num)))
  have hb' : (S.lam/2)*|S.parTime h-S.T|≤2*(C+1)*|h| := by
    exact hb.trans (by nlinarith [abs_nonneg h])
  rw [show K*|h| = (2*(C+1)*|h|)/(S.lam/2) by unfold K; ring]
  apply (le_div_iff₀ hm).mpr
  rw [mul_comm]
  exact hb'

#print axioms par_flow_close
#print axioms par_time_shift_bound
end
end SevenHomoclinic
