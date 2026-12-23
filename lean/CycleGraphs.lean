import MonotoneGraph
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem cycle_xi_period_of_period {a b A : ℝ} (p : PositivePeriodic a b A) (T : ℝ)
    (hp : Function.Periodic (cycleVec p) T) :
    Function.Periodic (cycleXi p) T := by
  intro t
  have hx := congrArg Prod.fst (hp t)
  have hy := congrArg Prod.snd (hp t)
  change p.X (t+T)=p.X t at hx
  change p.Y (t+T)=p.Y t at hy
  unfold cycleXi
  rw [hx,hy]

theorem cycle_logY_period_of_period {a b A : ℝ} (p : PositivePeriodic a b A) (T : ℝ)
    (hp : Function.Periodic (cycleVec p) T) :
    Function.Periodic (cycleLogY p) T := by
  intro t
  have hx := congrArg Prod.fst (hp t)
  change p.X (t+T)=p.X t at hx
  unfold cycleLogY
  rw [hx]

theorem cycle_xi_cont (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) : Continuous (cycleXi p) :=
  continuous_iff_continuousAt.mpr
    (fun t=>(cycle_projective_derivatives a b A ha hb hA p hn t).2.1.continuousAt)

theorem cycle_logY_cont (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) : Continuous (cycleLogY p) :=
  continuous_iff_continuousAt.mpr
    (fun t=>(cycle_projective_derivatives a b A ha hb hA p hn t).2.2.continuousAt)

def CycleArches.leftGraph {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A) :
    IncreasingGraph (cycleLogY B.p) (cycleXi B.p) := by
  have hc := cycle_logY_cont a b A ha hb hA B.p B.nonconstant
  refine ⟨0,B.mid,B.midTime.1,?_,hc,cycle_xi_cont a b A ha hb hA B.p B.nonconstant⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  exact (cycle_gap_deriv_sign a b A ha hb hA B.p B.nonconstant t).1 (B.leftGap t ht)

def CycleArches.rightGraph {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A) :
    IncreasingGraph (fun t=>cycleLogY B.p (-t)) (fun t=>cycleXi B.p (-t)) := by
  have hc := cycle_logY_cont a b A ha hb hA B.p B.nonconstant
  have hm : StrictAntiOn (cycleLogY B.p) (Icc B.mid B.T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    exact (cycle_gap_deriv_sign a b A ha hb hA B.p B.nonconstant t).2.1 (B.rightGap t ht)
  refine ⟨-B.T,-B.mid,neg_lt_neg B.midTime.2,?_,hc.comp continuous_neg,
    (cycle_xi_cont a b A ha hb hA B.p B.nonconstant).comp continuous_neg⟩
  intro p hp q hq hpq
  exact hm ⟨by linarith [hq.2],by linarith [hq.1]⟩ ⟨by linarith [hp.2],by linarith [hp.1]⟩ (neg_lt_neg hpq)

def CycleArches.upperGraph {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A) :
    IncreasingGraph (cycleXi B.p) (cycleLogY B.p) :=
  ⟨B.leftTurn,B.rightTurn,B.leftTime.2.trans B.rightTime.1,
    arch_Xi_strict_increasing a b A ha hb hA B,
    cycle_xi_cont a b A ha hb hA B.p B.nonconstant,
    cycle_logY_cont a b A ha hb hA B.p B.nonconstant⟩

def CycleArches.lowerGraph {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A) :
    IncreasingGraph (fun t=>cycleXi B.p (-t)) (fun t=>cycleLogY B.p (-t)) := by
  have hm := arch_Xi_strict_decreasing a b A ha hb hA B
  have h : B.rightTurn<B.T+B.leftTurn := by linarith [B.rightTime.2,B.leftTime.1]
  refine ⟨-(B.T+B.leftTurn),-B.rightTurn,neg_lt_neg h,?_,
    (cycle_xi_cont a b A ha hb hA B.p B.nonconstant).comp continuous_neg,
    (cycle_logY_cont a b A ha hb hA B.p B.nonconstant).comp continuous_neg⟩
  intro p hp q hq hpq
  exact hm ⟨by linarith [hq.2],by linarith [hq.1]⟩ ⟨by linarith [hp.2],by linarith [hp.1]⟩ (neg_lt_neg hpq)

theorem cycle_vgraph_ranges {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A) :
    (B.leftGraph ha hb hA).low=cycleLogY B.p 0 ∧
    (B.leftGraph ha hb hA).high=cycleLogY B.p B.mid ∧
    (B.rightGraph ha hb hA).low=cycleLogY B.p 0 ∧
    (B.rightGraph ha hb hA).high=cycleLogY B.p B.mid := by
  have hper := cycle_logY_period_of_period B.p B.T B.periodic 0
  rw [zero_add] at hper
  exact ⟨rfl,rfl,by unfold IncreasingGraph.low CycleArches.rightGraph; dsimp; rw [neg_neg,hper],
    by unfold IncreasingGraph.high CycleArches.rightGraph; dsimp; rw [neg_neg]⟩

theorem cycle_hgraph_ranges {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A) :
    (B.upperGraph ha hb hA).low=cycleXi B.p B.leftTurn ∧
    (B.upperGraph ha hb hA).high=cycleXi B.p B.rightTurn ∧
    (B.lowerGraph ha hb hA).low=cycleXi B.p B.leftTurn ∧
    (B.lowerGraph ha hb hA).high=cycleXi B.p B.rightTurn := by
  have hper := cycle_xi_period_of_period B.p B.T B.periodic B.leftTurn
  exact ⟨rfl,rfl,by unfold IncreasingGraph.low CycleArches.lowerGraph; dsimp; rw [neg_neg,add_comm B.T B.leftTurn,hper],
    by unfold IncreasingGraph.high CycleArches.lowerGraph; dsimp; rw [neg_neg]⟩

theorem cycle_xi_extrema {a b A : ℝ} (B : CycleArches a b A) :
    -1<cycleXi B.p B.leftTurn → cycleXi B.p B.leftTurn<1 ∧ 1<cycleXi B.p B.rightTurn := by
  intro _
  have hL := B.leftGap B.leftTurn B.leftTime
  have hR := B.rightGap B.rightTurn B.rightTime
  rw [cycle_turn_gap] at hL hR
  exact ⟨by linarith,by linarith⟩

#print axioms cycle_vgraph_ranges
#print axioms cycle_hgraph_ranges
end
end SevenHomoclinic
