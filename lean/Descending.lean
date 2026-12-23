import ArcOrder
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def reflectHeight (z : ℝ×ℝ) : ℝ×ℝ := (2*z.2+2-z.1,z.2)
def reversedReflect (u : ℝ→(ℝ×ℝ)) (t : ℝ) := reflectHeight (u (-t))

theorem reflect_gap (z : ℝ×ℝ) : heightGap (reflectHeight z)= -heightGap z := by
  unfold heightGap reflectHeight
  dsimp
  ring

theorem reversed_reflect_injective {u : ℝ→(ℝ×ℝ)} (hinj : Function.Injective u) :
    Function.Injective (reversedReflect u) := by
  intro s t he
  have hs := congrArg Prod.snd he
  change (u (-s)).2=(u (-t)).2 at hs
  have hf := congrArg Prod.fst he
  unfold reversedReflect reflectHeight at hf
  dsimp at hf
  have h1 : (u (-s)).1=(u (-t)).1 := by linarith
  have hh := hinj (Prod.ext h1 hs)
  linarith

structure DescendingArc (u : ℝ→(ℝ×ℝ)) where
  s : ℝ
  t : ℝ
  st : s<t
  mono : StrictAntiOn (fun q=>(u q).2) (Icc s t)
  cont : Continuous u
  leftZero : heightGap (u s)=0
  rightZero : heightGap (u t)=0
  negative : ∀ q∈Ioo s t,heightGap (u q)<0

def DescendingArc.low {u : ℝ→(ℝ×ℝ)} (C : DescendingArc u) := (u C.t).2
def DescendingArc.high {u : ℝ→(ℝ×ℝ)} (C : DescendingArc u) := (u C.s).2

def DescendingArc.toAscending {u : ℝ→(ℝ×ℝ)} (C : DescendingArc u) : AscendingArc (reversedReflect u) where
  s := -C.t
  t := -C.s
  st := neg_lt_neg C.st
  mono := by
    intro p hp q hq hpq
    exact C.mono ⟨by linarith [hq.2],by linarith [hq.1]⟩
      ⟨by linarith [hp.2],by linarith [hp.1]⟩ (neg_lt_neg hpq)
  cont := by
    unfold reversedReflect reflectHeight
    have hc := C.cont.comp continuous_neg
    exact (((continuous_const.mul hc.snd).add continuous_const).sub hc.fst).prodMk hc.snd
  leftZero := by unfold reversedReflect; rw [reflect_gap,neg_neg,C.rightZero,neg_zero]
  rightZero := by unfold reversedReflect; rw [reflect_gap,neg_neg,C.leftZero,neg_zero]
  positive := by
    intro q hq
    unfold reversedReflect
    rw [reflect_gap]
    exact neg_pos.mpr (C.negative (-q) ⟨by linarith [hq.2],by linarith [hq.1]⟩)

theorem descend_ascending_heights {u : ℝ→(ℝ×ℝ)} (C : DescendingArc u) :
    C.toAscending.low=C.low ∧ C.toAscending.high=C.high := by
  unfold AscendingArc.low AscendingArc.high DescendingArc.toAscending
    DescendingArc.low DescendingArc.high reversedReflect reflectHeight
  simp

theorem descending_arc_nesting {u : ℝ→(ℝ×ℝ)} (C D : DescendingArc u)
    (hinj : Function.Injective u) (hsep : C.t<D.s) (m : ℝ)
    (hC : C.low<m ∧ m<C.high) (hD : D.low<m ∧ m<D.high)
    (hL : C.low<D.low) : D.high<C.high := by
  have hsep' : D.toAscending.t<C.toAscending.s := neg_lt_neg hsep
  have hC' : C.toAscending.low<m ∧ m<C.toAscending.high := by simpa only [(descend_ascending_heights C).1,(descend_ascending_heights C).2] using hC
  have hD' : D.toAscending.low<m ∧ m<D.toAscending.high := by simpa only [(descend_ascending_heights D).1,(descend_ascending_heights D).2] using hD
  have hL' : C.toAscending.low<D.toAscending.low := by rwa [(descend_ascending_heights C).1,(descend_ascending_heights D).1]
  -- The generic arch lemma does not require time ordering; disjoint reverse arcs only.
  have hdis (y : ℝ) (hyC : y∈Icc C.toAscending.low C.toAscending.high)
      (hyD : y∈Icc D.toAscending.low D.toAscending.high) : C.toAscending.graph y≠D.toAscending.graph y :=
    Ne.symm (ascending_graph_nonintersect D.toAscending C.toAscending
      (reversed_reflect_injective hinj) hsep' y hyD hyC)
  have hh := nested_arches C.toAscending.low C.toAscending.high D.toAscending.low D.toAscending.high
    m C.toAscending.graph D.toAscending.graph hC'.1 hD'.1 hC'.2 hD'.2 hL'
    (graph_cont _).continuousOn (graph_cont _).continuousOn
    (graph_endpoint_values _).1 (graph_endpoint_values _).2
    (graph_endpoint_values _).1 (graph_endpoint_values _).2
    (graph_positive _) (graph_positive _) hdis
  simpa only [(descend_ascending_heights C).2,(descend_ascending_heights D).2] using hh

#print axioms reversed_reflect_injective
#print axioms descending_arc_nesting
end
end SevenHomoclinic
