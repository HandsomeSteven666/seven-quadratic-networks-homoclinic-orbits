import PrimitiveIntegral
open Set Filter
namespace SevenHomoclinic
noncomputable section

structure CycleArches (a b A : ℝ) where
  p : PositivePeriodic a b A
  nonconstant : NonconstantPeriodic p
  T : ℝ
  posT : 0<T
  periodic : Function.Periodic (cycleVec p) T
  injective : Set.InjOn (cycleVec p) (Ico 0 T)
  mid : ℝ
  leftTurn : ℝ
  rightTurn : ℝ
  leftTime : leftTurn∈Ioo 0 mid
  midTime : mid∈Ioo 0 T
  rightTime : rightTurn∈Ioo mid T
  gap0 : heightGap (cycleTurnVec p 0)=0
  gapMid : heightGap (cycleTurnVec p mid)=0
  minYneg : cycleLogY p 0<0
  maxYpos : 0<cycleLogY p mid
  leftGap : ∀ r∈Ioo 0 mid,0<heightGap (cycleTurnVec p r)
  rightGap : ∀ r∈Ioo mid T,heightGap (cycleTurnVec p r)<0
  leftPzero : cycleP p leftTurn=0
  rightPzero : cycleP p rightTurn=0
  leftNeg : ∀ r∈Ico 0 leftTurn,cycleP p r<0
  leftPos : ∀ r∈Ioc leftTurn mid,0<cycleP p r
  rightPos : ∀ r∈Ico mid rightTurn,0<cycleP p r
  rightNeg : ∀ r∈Ioc rightTurn T,cycleP p r<0

theorem cycle_P_period_of_period {a b A : ℝ} (p : PositivePeriodic a b A) (T : ℝ)
    (hp : Function.Periodic (cycleVec p) T) :
    Function.Periodic (cycleP p) T := by
  intro t
  have hx := congrArg Prod.fst (hp t)
  have hy := congrArg Prod.snd (hp t)
  change p.X (t+T)=p.X t at hx
  change p.Y (t+T)=p.Y t at hy
  unfold cycleP cycleXi cycleLogY
  rw [hx,hy]

theorem cycle_arches_from_orbit (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) :
    ∃ s,∃ B : CycleArches a b A,B.p=cycleShift p s := by
  obtain ⟨s,hs⟩ := cycle_centered_at_min a b A ha hb hA p hn
  let q := cycleShift p s
  change heightGap (cycleTurnVec q 0)=0 ∧
    (∀ t,(cycleTurnVec q 0).2≤(cycleTurnVec q t).2) ∧ (cycleTurnVec q 0).2<0 at hs
  have hq := cycle_shift_nonconstant p hn s
  obtain ⟨T,hT,hper,hmin,hinj⟩ := cycle_primitive_period q hq
  obtain ⟨m,hm,hm0,hleft,hright⟩ := cycle_exactly_two_turns a b A ha hb hA q hq T hT hper hinj hs.1 hs.2.1 hs.2.2
  have hmax : 0<cycleLogY q m := by
    rcases cycle_turn_sign a b A ha hb hA q hq m hm0 with h|h
    · have hh := cycle_consecutive_turns a b A ha hb hA q hq 0 m hm.1 hs.1 hm0
        (fun t ht=>ne_of_gt (hleft t ht))
      have h' := hh.1 hs.2.2
      linarith [h'.1]
    · exact h.1
  have hpc : Continuous (cycleP q) := continuous_iff_continuousAt.mpr
    (fun t=>(cycle_P_deriv a b A ha hb hA q hq t).continuousAt)
  have hpd (t : ℝ) : DifferentiableAt ℝ (cycleP q) t := (cycle_P_deriv a b A ha hb hA q hq t).differentiableAt
  have hP0 : cycleP q 0<0 := (cycle_P_at_vertical_turn a b A ha hb hA q 0 hs.1).1 hs.2.2
  have hPm : 0<cycleP q m := (cycle_P_at_vertical_turn a b A ha hb hA q m hm0).2 hmax
  have hPT : cycleP q T=cycleP q 0 := by simpa using (cycle_P_period_of_period q T hper) 0
  obtain ⟨L,hL,hL0,hLneg,hLpos⟩ := unique_upcross_interval (cycleP q) 0 m hm.1 hpc hpd
    (fun t ht he=>by
      have hh := hleft t ht
      rw [cycle_turn_gap] at hh
      exact (cycle_P_zero_cross a b A ha hb hA q hq t he).1 (by linarith))
    hP0 hPm
  obtain ⟨R,hR,hR0,hRneg,hRpos⟩ := unique_upcross_interval (fun t=>-cycleP q t) m T hm.2 hpc.neg
    (fun t=>(hpd t).neg)
    (fun t ht he=>by
      have hh := hright t ht
      rw [cycle_turn_gap] at hh
      have he' := neg_eq_zero.mp he
      rw [(hpd t).hasDerivAt.neg.deriv]
      exact neg_pos.mpr ((cycle_P_zero_cross a b A ha hb hA q hq t he').2 (by linarith)))
    (neg_lt_zero.mpr hPm) (by change 0 < -cycleP q T; rw [hPT]; exact neg_pos.mpr hP0)
  refine ⟨s,⟨q,hq,T,hT,hper,hinj,m,L,R,hL,hm,hR,hs.1,hm0,hs.2.2,hmax,hleft,hright,hL0,
    neg_eq_zero.mp hR0,hLneg,hLpos,?_,?_⟩,rfl⟩
  · intro t ht
    exact neg_lt_zero.mp (hRneg t ht)
  · intro t ht
    exact neg_pos.mp (hRpos t ht)

theorem arch_Xi_strict_increasing (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (B : CycleArches a b A) : StrictMonoOn (cycleXi B.p) (Icc B.leftTurn B.rightTurn) := by
  have hc : Continuous (cycleXi B.p) := continuous_iff_continuousAt.mpr
    (fun t=>(cycle_projective_derivatives a b A ha hb hA B.p B.nonconstant t).2.1.continuousAt)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  have hd := cycle_projective_derivatives a b A ha hb hA B.p B.nonconstant t
  have he : HasDerivAt (cycleXi B.p) (cycleSpeed B.p t*cycleP B.p t) t := hd.2.1
  rw [he.deriv]
  apply mul_pos hd.1
  rcases le_total t B.mid with h|h
  · exact B.leftPos t ⟨ht.1,h⟩
  · exact B.rightPos t ⟨h,ht.2⟩

theorem arch_Xi_strict_decreasing (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (B : CycleArches a b A) :
    StrictAntiOn (cycleXi B.p) (Icc B.rightTurn (B.T+B.leftTurn)) := by
  have hc : Continuous (cycleXi B.p) := continuous_iff_continuousAt.mpr
    (fun t=>(cycle_projective_derivatives a b A ha hb hA B.p B.nonconstant t).2.1.continuousAt)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  have hd := cycle_projective_derivatives a b A ha hb hA B.p B.nonconstant t
  have he : HasDerivAt (cycleXi B.p) (cycleSpeed B.p t*cycleP B.p t) t := hd.2.1
  rw [he.deriv]
  apply mul_neg_of_pos_of_neg hd.1
  rcases le_total t B.T with h|h
  · exact B.rightNeg t ⟨ht.1,h⟩
  · have hper := cycle_P_period_of_period B.p B.T B.periodic (t-B.T)
    rw [sub_add_cancel] at hper
    rw [hper]
    exact B.leftNeg _ ⟨by linarith,by linarith [ht.2]⟩

#print axioms cycle_arches_from_orbit
#print axioms arch_Xi_strict_increasing
#print axioms arch_Xi_strict_decreasing
end
end SevenHomoclinic
