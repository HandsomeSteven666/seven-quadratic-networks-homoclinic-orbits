import NormalParam
import BracketPersistence
import OscillationSaddle
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem param_compact_neighborhood (K : Set ℝ) (hK : IsCompact K) (q : ℝ×ℝ)
    (O : Set (ℝ×(ℝ×ℝ))) (hO : IsOpen O) (hsub : K ×ˢ ({q}:Set (ℝ×ℝ)) ⊆ O) :
    ∃ U : Set (ℝ×ℝ), IsOpen U ∧ q∈U ∧ K ×ˢ U⊆O := by
  obtain ⟨V,U,hV,hU,hKV,hqU,hVU⟩ := generalized_tube_lemma hK isCompact_singleton hO hsub
  exact ⟨U,hU,hqU (by simp),fun z hz=>hVU ⟨hKV hz.1,hz.2⟩⟩

theorem cycle_at_minimum (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) :
    ∃ u : ℝ→(ℝ×ℝ), ∃ y0 : ℝ, 0<y0 ∧ y0<Sy b ∧ u 0=sectionPoint y0 ∧
      Function.Periodic u p.T ∧
      (∀ t,0<(u t).1 ∧ 0<(u t).2 ∧ ‖u t‖≤max (b/(a-1)) (Sy a)) ∧
      ∀ t,HasDerivAt u (normalField a b A (u t)) t := by
  have hc : Continuous p.Y := continuous_iff_continuousAt.mpr (fun t=>(p.dY t).continuousAt)
  obtain ⟨s,hmin⟩ := periodic_min_exists p.Y p.T p.posT p.periodicY hc
  have hlocal : IsLocalMin p.Y s := (isMinOn_univ_iff.mpr hmin).isLocalMin (by simp)
  have hg := (p.dY s).deriv.symm.trans hlocal.deriv_eq_zero
  have hH : p.X s-p.Y s-1=0 := (mul_eq_zero.mp hg).resolve_left (ne_of_gt (p.positiveY s))
  have hYle : p.Y s≤Sy b := by
    rcases min_Y_outside_interval a b A ha hb hA p s hmin with h|h
    · exact h
    · exact False.elim ((not_lt_of_ge h) (strict_periodic_rectangle a b A ha hb hA p hn s).2)
  have hpY : p.Y s<Sy b := by
    apply lt_of_le_of_ne hYle
    intro he
    let v := fun t=>(p.X t,p.Y t)
    have hd (t : ℝ) : HasDerivAt v (normalField a b A (v t)) t := by
      exact (p.dX t).prodMk (p.dY t)
    have hS : Sx b-Sy b-1=0 := by
      unfold Sx Sy
      field_simp [ne_of_gt (sub_pos.mpr (ha.trans hb))]
    have hvt : v s=(Sx b,Sy b) := Prod.ext (by change p.X s=Sx b; linarith) he
    have hzero : normalField a b A (v s)=0 := by
      rw [hvt]
      unfold normalField f g
      apply Prod.ext
      · change A*(Sx b-a*Sy b)*(Sx b-b*Sy b)=0
        unfold Sx Sy
        field_simp [ne_of_gt (sub_pos.mpr (ha.trans hb))]
      · change Sy b*(Sx b-Sy b-1)=0
        rw [hS,mul_zero]
    have hconst := normal_equilibrium_hit_const a b A v hd s hzero
    obtain ⟨t,ht⟩ := hn
    have hEq := (hconst t).trans (hconst 0).symm
    exact ht.elim (fun h=>h (congrArg Prod.fst hEq)) (fun h=>h (congrArg Prod.snd hEq))
  let u := fun t=>(p.X (s+t),p.Y (s+t))
  refine ⟨u,p.Y s,p.positiveY s,hpY,?_,?_,?_,?_⟩
  · unfold u sectionPoint
    simp only [add_zero]
    exact Prod.ext (by change p.X s=1+p.Y s; linarith) rfl
  · intro t
    unfold u
    rw [show s+(t+p.T)=s+t+p.T by ring,p.periodicX,p.periodicY]
  · intro t
    have hrect := periodic_rectangle a b A ha hb hA p (s+t)
    refine ⟨p.positiveX _,p.positiveY _,?_⟩
    unfold u
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (p.positiveX _),abs_of_pos (p.positiveY _)]
    exact max_le_max hrect.1 hrect.2
  · intro t
    have ht : HasDerivAt (fun q : ℝ=>s+q) 1 t := (hasDerivAt_id t).const_add s
    have hx := (p.dX (s+t)).comp t ht
    have hy := (p.dY (s+t)).comp t ht
    simpa [u,normalField,Function.comp_def] using hx.prodMk hy

theorem local_cycle_box_exists_below (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) :
    ∃ C : CycleBox a b,∃ y0, ∃ h : (A,y0)∈C.R.U, y0<Sy b ∧ C.R.time ⟨(A,y0),h⟩=p.T ∧ C.displacement ⟨(A,y0),h⟩=0 := by
  classical
  obtain ⟨u,y0,hy0,hyb,hu0,hper,hbox,hdu⟩ := cycle_at_minimum a b A ha hb hA p hn
  let R := max (b/(a-1)) (Sy a)+1
  have hRp : 0<R := by
    have hh : 0<b/(a-1) := div_pos (by linarith) (sub_pos.mpr ha)
    dsimp [R]
    linarith [le_max_left (b/(a-1)) (Sy a)]
  obtain ⟨P,hPc,hPF⟩ := normal_param_family a b R hRp
  let B := P.B A
  have he : u=B.flow (sectionPoint y0) := by
    apply flow_unique B u (B.flow (sectionPoint y0))
    · intro t
      rw [hPF _ _ (by have hh := (hbox t).2.2; dsimp [R]; linarith)]
      exact hdu t
    · exact flow_deriv B _
    · rw [flow_zero,hu0]
  let q0 : ℝ×ℝ := (A,y0)
  let Uflow := fun q : ℝ×ℝ=>fun t=>(P.B q.1).flow (sectionPoint q.2) t
  have hflowC : Continuous (fun r : ℝ×(ℝ×ℝ)=>Uflow r.2 r.1) := by
    have hsec : Continuous (fun r : ℝ×(ℝ×ℝ)=>sectionPoint r.2.2) := by unfold sectionPoint; fun_prop
    exact (param_flow_continuous P).comp ((continuous_fst.comp continuous_snd).prodMk
      (hsec.prodMk continuous_fst))
  have hbase (t : ℝ) : Uflow q0 t=u t := (congrFun he t).symm
  let F := fun q t=>heightGap (Uflow q t)
  have hFcont : Continuous (fun r : (ℝ×ℝ)×ℝ=>F r.1 r.2) := by
    have hc : Continuous (fun r : ℝ×(ℝ×ℝ)=>heightGap (Uflow r.2 r.1)) := by
      unfold heightGap
      exact (hflowC.fst.sub hflowC.snd).sub continuous_const
    exact hc.comp (continuous_snd.prodMk continuous_fst)
  let D := fun q t=> ((P.B q.1).F (Uflow q t)).1-((P.B q.1).F (Uflow q t)).2
  have hDcont : Continuous (fun r : ℝ×(ℝ×ℝ)=>D r.2 r.1) := by
    have hh := hPc.comp ((continuous_fst.comp continuous_snd).prodMk hflowC)
    exact hh.fst.sub hh.snd
  have hperiod : u p.T=u 0 := by simpa using hper 0
  have hA1 : 0<1-(a-1)*y0 := by
    have hYs : Sy b<Sy a := one_div_lt_one_div_of_lt (sub_pos.mpr ha) (by linarith)
    have hh := (lt_div_iff₀ (sub_pos.mpr ha)).mp (hyb.trans hYs)
    linarith
  have hB1 : 0<1-(b-1)*y0 := by
    have hh := (lt_div_iff₀ (sub_pos.mpr (ha.trans hb))).mp hyb
    linarith
  have hposD : 0<D q0 p.T := by
    unfold D
    rw [hbase,hperiod,hu0]
    rw [hPF _ _ (by rw [←hu0]; have hh := (hbox 0).2.2; dsimp [R]; linarith)]
    change 0<f a b A (1+y0) y0-g (1+y0) y0
    unfold f g
    have h1 : 1+y0-a*y0=1-(a-1)*y0 := by ring
    have h2 : 1+y0-b*y0=1-(b-1)*y0 := by ring
    rw [h1,h2,show 1+y0-y0-1=0 by ring,mul_zero,sub_zero]
    exact mul_pos (mul_pos hA hA1) hB1
  have hF0 : F q0 p.T=0 := by
    unfold F
    rw [hbase,hperiod,hu0]
    unfold sectionPoint heightGap
    ring
  have hDtime : Continuous (D q0) := hDcont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r,hr,hnear⟩ := Metric.mem_nhds_iff.mp (hDtime.continuousAt (Ioi_mem_nhds hposD))
  let η := min (r/2) (p.T/2)
  have hη : 0<η := lt_min (by positivity) (by linarith [p.posT])
  let lo := p.T-η
  let hi := p.T+η
  have hlo : 0<lo := by dsimp [lo,η]; linarith [min_le_right (r/2) (p.T/2),p.posT]
  have horder : lo<hi := by dsimp [lo,hi]; linarith
  have hDbase (t : ℝ) (ht : t∈Icc lo hi) : 0<D q0 t := by
    apply hnear
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [lo,hi] at ht
    have hh := min_le_left (r/2) (p.T/2)
    dsimp [η] at ht
    constructor <;> linarith [ht.1,ht.2]
  let O1 := {r : ℝ×(ℝ×ℝ) | 0<D r.2 r.1}
  have hO1 : IsOpen O1 := isOpen_Ioi.preimage hDcont
  obtain ⟨U1,hU1,hq1,h1⟩ := param_compact_neighborhood (Icc lo hi) isCompact_Icc q0 O1 hO1
    (fun r hr=>by have he : r.2=q0 := hr.2; change 0<D r.2 r.1; rw [he]; exact hDbase _ hr.1)
  have hPosCont1 : IsOpen {r : ℝ×(ℝ×ℝ) | 0<(Uflow r.2 r.1).1} := isOpen_Ioi.preimage hflowC.fst
  have hPosCont2 : IsOpen {r : ℝ×(ℝ×ℝ) | 0<(Uflow r.2 r.1).2} := isOpen_Ioi.preimage hflowC.snd
  have hNorm : IsOpen {r : ℝ×(ℝ×ℝ) | ‖Uflow r.2 r.1‖<R} := isOpen_Iio.preimage (continuous_norm.comp hflowC)
  let O2 := {r : ℝ×(ℝ×ℝ) | 0<(Uflow r.2 r.1).1 ∧ 0<(Uflow r.2 r.1).2 ∧ ‖Uflow r.2 r.1‖<R}
  have hO2 : IsOpen O2 := hPosCont1.inter (hPosCont2.inter hNorm)
  obtain ⟨U2,hU2,hq2,h2⟩ := param_compact_neighborhood (Icc 0 hi) isCompact_Icc q0 O2 hO2
    (fun r hr=>by
      have he : r.2=q0 := hr.2
      change 0<(Uflow r.2 r.1).1 ∧ 0<(Uflow r.2 r.1).2 ∧ ‖Uflow r.2 r.1‖<R
      rw [he,hbase]
      exact ⟨(hbox _).1,(hbox _).2.1,by dsimp [R]; linarith [(hbox r.1).2.2]⟩)
  have hFderiv (q : ℝ×ℝ) (t : ℝ) : HasDerivAt (F q) (D q t) t := by
    have hx : HasDerivAt (fun t=>(Uflow q t).1) ((P.B q.1).F (Uflow q t)).1 t := (flow_deriv _ _ _).fst
    have hy : HasDerivAt (fun t=>(Uflow q t).2) ((P.B q.1).F (Uflow q t)).2 t := (flow_deriv _ _ _).snd
    exact (hx.sub hy).sub_const 1
  have hFmono (q : ℝ×ℝ) (hq : q∈U1) : StrictMonoOn (F q) (Icc lo hi) := by
    have hc : Continuous (F q) := continuous_iff_continuousAt.mpr (fun t=>(hFderiv q t).continuousAt)
    apply strictMonoOn_of_deriv_pos (convex_Icc lo hi) hc.continuousOn
    intro t ht
    rw [(hFderiv q t).deriv]
    exact h1 (show (t,q)∈Icc lo hi ×ˢ U1 from ⟨interior_subset ht,hq⟩)
  have hplo : lo<p.T := by dsimp [lo]; linarith
  have hphi : p.T<hi := by dsimp [hi]; linarith
  have hpMem : p.T∈Icc lo hi := ⟨le_of_lt hplo,le_of_lt hphi⟩
  have hleft := hFmono q0 hq1 ⟨le_rfl,le_of_lt horder⟩ hpMem hplo
  rw [hF0] at hleft
  have hright := hFmono q0 hq1 hpMem ⟨le_of_lt horder,le_rfl⟩ hphi
  rw [hF0] at hright
  let U3 := {q : ℝ×ℝ | F q lo<0}
  let U4 := {q : ℝ×ℝ | 0<F q hi}
  have hU3 : IsOpen U3 := isOpen_Iio.preimage (hFcont.comp (continuous_id.prodMk continuous_const))
  have hU4 : IsOpen U4 := isOpen_Ioi.preimage (hFcont.comp (continuous_id.prodMk continuous_const))
  let U := U1∩(U2∩(U3∩U4))
  have hU : IsOpen U := hU1.inter (hU2.inter (hU3.inter hU4))
  have hq : q0∈U := ⟨hq1,hq2,hleft,hright⟩
  let box : ReturnBox := ⟨U,lo,hi,horder,F,hFcont,fun q h=>h.2.2.1,fun q h=>h.2.2.2,fun q h=>hFmono q h.1⟩
  let C : CycleBox a b := ⟨P,box,hU,hlo,fun _ _=>rfl,
    (fun q h t ht=>by have hh := h2 (show (t,q)∈Icc 0 hi ×ˢ U2 from ⟨ht,h.2.1⟩); exact ⟨hh.1,hh.2.1⟩),
    (fun q h t ht=>by have hh := h2 (show (t,q)∈Icc 0 hi ×ˢ U2 from ⟨ht,h.2.1⟩); exact hPF _ _ (le_of_lt hh.2.2))⟩
  have ht0 : C.R.time ⟨q0,hq⟩=p.T := by
    have hM := hFmono q0 hq1
    have hh := return_time_mem C.R ⟨q0,hq⟩
    apply hM.injOn (Ioo_subset_Icc_self hh) hpMem
    exact (return_time_zero C.R _).trans hF0.symm
  refine ⟨C,y0,hq,hyb,ht0,?_⟩
  unfold CycleBox.displacement
  rw [ht0]
  change (Uflow q0 p.T).2-y0=0
  rw [hbase,hperiod,hu0]
  simp [sectionPoint]

theorem local_cycle_box_exists (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) :
    ∃ C : CycleBox a b,∃ y0, ∃ h : (A,y0)∈C.R.U, C.displacement ⟨(A,y0),h⟩=0 := by
  obtain ⟨C,y,hq,_,_,hf⟩ := local_cycle_box_exists_below a b A ha hb hA p hn
  exact ⟨C,y,hq,hf⟩

#print axioms local_cycle_box_exists_below
#print axioms cycle_at_minimum
#print axioms local_cycle_box_exists
end
end SevenHomoclinic
