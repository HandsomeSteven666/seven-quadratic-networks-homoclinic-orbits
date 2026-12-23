import ReturnMultiplier
import LienardCriterion
open scoped Topology
namespace SevenHomoclinic
noncomputable section

/-- An alternative sufficient mathematical input for the original seven-network
existence theorem: the characteristic exponent of every actual periodic
trajectory above the Hopf value is nonzero. -/
def DivergenceNonzero (a b : ℝ) : Prop :=
  ∀ S : ReturnSetup a b, hopfValue a b<S.A → traceInt S.traceFun S.T≠0

theorem nondegenerate_of_divergence_nonzero (a b : ℝ) (ha : 1<a) (hb : a<b)
    (h : DivergenceNonzero a b) : CycleReturnNondegenerate a b := by
  intro A hA hc
  obtain ⟨p,hp⟩ := hc
  have hApos := (one_div_pos.mpr (sub_pos.mpr hb)).trans hA
  obtain ⟨C,y,hq,hy,hT,hfix⟩ := local_cycle_box_exists_below a b A ha hb hApos p hp
  let S : ReturnSetup a b := ⟨C,A,y,hq,hfix,hApos,hy,ha,hb⟩
  have hn := h S hA
  let d := Real.exp (traceInt S.traceFun S.T)-1
  have hd : d≠0 := by
    intro hd
    apply hn
    have he : Real.exp (traceInt S.traceFun S.T)=Real.exp 0 := by
      rw [Real.exp_zero]
      unfold d at hd
      linarith
    exact Real.exp_injective he
  exact ⟨C,y,hq,hfix,d,hd,setup_return_multiplier a b S⟩

theorem normalized_existence_of_divergence_nonzero
    (h : ∀ a b,1<a → a<b → DivergenceNonzero a b) : NormalizedExistence :=
  normalized_existence_of_nondegenerate_return
    (fun a b ha hb=>nondegenerate_of_divergence_nonzero a b ha hb (h a b ha hb))

#print axioms nondegenerate_of_divergence_nonzero
#print axioms normalized_existence_of_divergence_nonzero
end
end SevenHomoclinic
