import RadialOrder
import AngularTrap
import CycleMap
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem flow_pair_return (B : BoundedField) (x : ℝ×ℝ) (s t : ℝ)
    (h : B.flow x s=B.flow x t) : B.flow x (t-s)=x := by
  have he := congrArg (fun z=>B.flow z (-s)) h
  change B.flow (B.flow x s) (-s)=B.flow (B.flow x t) (-s) at he
  rw [flow_add,flow_add,add_neg_cancel,flow_zero] at he
  simpa only [sub_eq_add_neg] using he.symm

theorem rotating_recurrent_periodic (B : BoundedField) (x : ℝ×ℝ)
    (hrec : x∈omegaSet (B.flow x)) (hn : ∀ t,B.flow x t≠0)
    (hω : ∀ t, ((B.flow x t).1^2+(B.flow x t).2^2)/2 ≤
      (B.flow x t).1*(B.F (B.flow x t)).2-(B.flow x t).2*(B.F (B.flow x t)).1) :
    ∃ P>0, Function.Periodic (B.flow x) P := by
  classical
  let p : PolarCurve := ⟨fun t=>(B.flow x t).1,fun t=>(B.flow x t).2,
    fun t=>(B.F (B.flow x t)).1,fun t=>(B.F (B.flow x t)).2,
    fun t=>(flow_deriv B x t).fst,fun t=>(flow_deriv B x t).snd,
    (B.lip.continuous.comp (flow_continuous_time B x)).fst,
    (B.lip.continuous.comp (flow_continuous_time B x)).snd,
    fun t=>by simpa only [Prod.mk.eta] using hn t⟩
  have hωp (t : ℝ) : 1/2≤p.omega t := by
    unfold PolarCurve.omega
    apply (le_div_iff₀ (polar_sum_pos p t)).mpr
    have hh := hω t
    dsimp [p]
    linarith
  obtain ⟨hm,hs⟩ := theta_order_iso p hωp
  let E := hm.orderIsoOfSurjective p.theta hs
  let ρ := fun s=>p.radius (E.symm s)
  have hρ : Continuous ρ := (polar_radius_cont p).comp E.symm.continuous
  let P := 2*Real.pi
  have hP : 0<P := mul_pos (by norm_num) Real.pi_pos
  by_contra! hno
  have hneq (s : ℝ) : ρ (s+P)≠ρ s := by
    intro he
    let t1 := E.symm s
    let t2 := E.symm (s+P)
    have ht1 : p.theta t1=s := E.apply_symm_apply s
    have ht2 : p.theta t2=s+P := E.apply_symm_apply (s+P)
    have ht : t1<t2 := E.symm.strictMono (by linarith)
    have hθ : p.theta t2=p.theta t1+2*Real.pi := by rw [ht1,ht2]
    have heq := polar_equal_after_rotation p t1 t2 hθ he
    have hf : B.flow x t1=B.flow x t2 := by
      dsimp [p] at heq
      simpa only [Prod.mk.eta] using heq.symm
    have hr := flow_pair_return B x t1 t2 hf
    apply hno (t2-t1) (by linarith)
    intro t
    rw [add_comm,←flow_add,hr]
  obtain ⟨ε,hε,hgap⟩ := radial_sequence_gap ρ hρ P hP hneq
  let R := fun z : ℝ×ℝ=>Real.sqrt (z.1^2+z.2^2)
  let D := fun z : ℝ×ℝ=>x.1*z.1+x.2*z.2
  let π := fun z : ℝ×ℝ=>x.1*z.2-x.2*z.1
  have hcR : Continuous R := by unfold R; fun_prop
  have hcD : Continuous D := by unfold D; fun_prop
  have hcπ : Continuous π := by unfold π; fun_prop
  have hzero : B.flow x 0=x := flow_zero B x
  have hposD : 0<D x := by
    change 0 < x.1*x.1+x.2*x.2
    have hh := polar_sum_pos p 0
    dsimp [p] at hh
    rw [hzero] at hh
    nlinarith
  have hRclose : {z : ℝ×ℝ | dist (R z) (R x)<ε}∈𝓝 x :=
    hcR.continuousAt (Metric.ball_mem_nhds (R x) hε)
  have hDclose : {z : ℝ×ℝ | 0<D z}∈𝓝 x :=
    hcD.continuousAt (Ioi_mem_nhds hposD)
  obtain ⟨δ,hδ,hδclose⟩ := Metric.mem_nhds_iff.mp (inter_mem hRclose hDclose)
  let d := x.1*(B.F x).2-x.2*(B.F x).1
  have hd : HasDerivAt (π ∘ B.flow x) d 0 := by
    have hU := p.derivU 0
    have hV := p.derivV 0
    have h := (hV.const_mul x.1).sub (hU.const_mul x.2)
    dsimp [p] at h
    rw [hzero] at h
    exact h
  have hdp : 0<d := by
    have hh := hω 0
    rw [hzero] at hh
    have hsum := polar_sum_pos p 0
    dsimp [p] at hsum
    rw [hzero] at hsum
    dsimp [d]
    linarith
  obtain ⟨t,ht,hte,hclose⟩ := transverse_returns B x hrec π hcπ d hd hdp δ hδ 0
  have hnear := hδclose hclose
  have hcross : p.U 0*p.V t-p.V 0*p.U t=0 := by
    dsimp [p]
    rw [hzero]
    change π (B.flow x t)=0
    rw [hte]
    unfold π
    ring
  have hdot : 0<p.U 0*p.U t+p.V 0*p.V t := by
    dsimp [p]
    rw [hzero]
    exact hnear.2
  obtain ⟨n,hnθ⟩ := polar_ray_angle p t hcross hdot
  have hθp : 0<p.theta t := by
    have hh := hm (by exact ht)
    rwa [theta_zero] at hh
  have hnpos : 0<n := by
    by_contra! h
    have hh : (n:ℝ)≤0 := Int.cast_nonpos.mpr h
    rw [hnθ] at hθp
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hh (le_of_lt hP))) hθp
  let k := n.toNat
  have hk : 0<k := by unfold k; omega
  have hkn : (k:ℝ)=(n:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnpos)
  have htphase : E.symm ((k:ℝ)*P)=t := by
    apply E.injective
    rw [E.apply_symm_apply]
    change (k:ℝ)*P=p.theta t
    rw [hkn,hnθ]
  have h0phase : E.symm 0=0 := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (theta_zero p).symm
  have hrclose : |ρ ((k:ℝ)*P)-ρ 0|<ε := by
    unfold ρ
    rw [htphase,h0phase]
    have hh := hnear.1
    change dist (R (B.flow x t)) (R x)<ε at hh
    rw [Real.dist_eq] at hh
    unfold R at hh
    unfold PolarCurve.radius
    dsimp [p]
    rw [hzero]
    exact hh
  exact (not_lt_of_ge (hgap k hk)) hrclose

#print axioms rotating_recurrent_periodic
end
end SevenHomoclinic

namespace SevenHomoclinic
noncomputable section

theorem cycle_exists_of_angular_trap {a b A : ℝ} (hb : 1<b) (T : CriticalTrap a b A)
    (hang : ∀ z : ℝ×ℝ, ‖z‖≤T.R → (z.1^2+z.2^2)/2≤angularCross a b A z) :
    cycleExists a b A := by
  obtain ⟨B,K,hK,hne,hsub,hF,hinv⟩ := compact_invariant_equilibrium_free hb T
  obtain ⟨x,hx,hrec⟩ := minimal_orbit_recurrent B K hK hne hinv
  have hreg (t : ℝ) : B.flow x t∈T.region := hsub (hinv x hx t)
  have hfields (t : ℝ) := (hF _ (hinv x hx t)).1
  have hn (t : ℝ) : B.flow x t≠0 := by
    intro hz
    have hh := (hreg t).2.2
    rw [hz] at hh
    unfold innerEnergy innerCoordinates sourceForm at hh
    simp at hh
    linarith [T.posd]
  have hw (t : ℝ) : ((B.flow x t).1^2+(B.flow x t).2^2)/2 ≤
      (B.flow x t).1*(B.F (B.flow x t)).2-(B.flow x t).2*(B.F (B.flow x t)).1 := by
    rw [hfields t]
    exact hang _ (hreg t).1
  obtain ⟨P,hP,hper⟩ := rotating_recurrent_periodic B x hrec hn hw
  exact chart_cycle_to_normalized a b A hb T _ P hP hper (fun t=>⟨hreg t,by rw [←hfields t]; exact flow_deriv B x t⟩)

theorem hopf_start_unconditional (a b : ℝ) (ha : 1<a) (hb : a<b) :
    HopfStart a b := by
  obtain ⟨δ,hδ,htrap⟩ := critical_trap_positive_angular_exists a b ha hb
  refine ⟨δ,hδ,?_⟩
  intro A h1 h2
  obtain ⟨T,hT⟩ := htrap A h1 h2
  exact cycle_exists_of_angular_trap (ha.trans hb) T hT

#print axioms cycle_exists_of_angular_trap
#print axioms hopf_start_unconditional
end
end SevenHomoclinic
