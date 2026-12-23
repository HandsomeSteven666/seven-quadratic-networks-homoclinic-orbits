import Turning
import Transverse
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem signed_deriv_sides (F : ℝ→ℝ) (t d : ℝ) (hd : HasDerivAt F d t) (h0 : F t=0) (hn : d≠0) :
    ∃ δ>0, ∀ s, 0<s → s<δ →
      (0<d → F (t-s)<0 ∧ 0<F (t+s)) ∧ (d<0 → 0<F (t-s) ∧ F (t+s)<0) := by
  have ht : HasDerivAt (fun q : ℝ=>t+q) 1 0 := (hasDerivAt_id 0).const_add t
  have hd' : HasDerivAt F d (t+0) := by simpa using hd
  have h := hd'.comp 0 ht
  have h' : HasDerivAt (fun q : ℝ=>F (t+q)) d 0 := by simpa [Function.comp_def] using h
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · obtain ⟨δ,hδ,hd'⟩ := positive_deriv_sides (fun q=>-F (t+q)) (-d) h'.neg (neg_pos.mpr hneg)
    refine ⟨δ,hδ,?_⟩
    intro s hs hsd
    obtain ⟨h1,h2⟩ := hd' s hs hsd
    simp only [←sub_eq_add_neg,add_zero,h0,neg_zero] at h1 h2
    exact ⟨fun hp=>False.elim (by linarith),fun _=>⟨neg_lt_zero.mp h1,neg_pos.mp h2⟩⟩
  · obtain ⟨δ,hδ,hd'⟩ := positive_deriv_sides _ d h' hpos
    refine ⟨δ,hδ,?_⟩
    intro s hs hsd
    obtain ⟨h1,h2⟩ := hd' s hs hsd
    simp only [←sub_eq_add_neg,add_zero,h0] at h1 h2
    exact ⟨fun _=>⟨h1,h2⟩,fun hn=>False.elim (by linarith)⟩

theorem first_later_turn (F : ℝ→ℝ) (hcont : Continuous F) (t d : ℝ)
    (hd : HasDerivAt F d t) (h0 : F t=0) (hn : d≠0)
    (hex : ∃ s>t,F s=0) :
    ∃ s>t,F s=0 ∧ ∀ q∈Ioo t s,F q≠0 := by
  obtain ⟨δ,hδ,hside⟩ := signed_deriv_sides F t d hd h0 hn
  have hgap : ∀ q∈Ioo t (t+δ),F q≠0 := by
    intro q hq he
    have h := hside (q-t) (by linarith [hq.1]) (by linarith [hq.2])
    rcases lt_or_gt_of_ne hn with hdneg|hdpos
    · have hh := (h.2 hdneg).2
      rw [show t+(q-t)=q by ring,he] at hh
      exact (lt_irrefl 0) hh
    · have hh := (h.1 hdpos).2
      rw [show t+(q-t)=q by ring,he] at hh
      exact (lt_irrefl 0) hh
  let S := {s : ℝ | t+δ/2≤s ∧ F s=0}
  have hSne : S.Nonempty := by
    obtain ⟨s,hs,hFs⟩ := hex
    have hh : t+δ≤s := by
      by_contra! h
      exact hgap s ⟨hs,h⟩ hFs
    exact ⟨s,by dsimp [S]; exact ⟨by linarith,hFs⟩⟩
  have hSb : BddBelow S := ⟨t+δ/2,fun _ h=>h.1⟩
  have hSc : IsClosed S := (isClosed_Ici : IsClosed (Ici (t+δ/2))).inter
    (isClosed_eq hcont continuous_const)
  have hInf : sInf S∈S := by
    have hh := csInf_mem_closure hSne hSb
    rwa [hSc.closure_eq] at hh
  have ht : t<sInf S := by have hh := hInf.1; linarith
  refine ⟨sInf S,ht,hInf.2,?_⟩
  intro q hq he
  by_cases h : q<t+δ
  · exact hgap q ⟨hq.1,h⟩ he
  · have hqS : q∈S := ⟨by linarith [le_of_not_gt h],he⟩
    exact (not_lt_of_ge (csInf_le hSb hqS)) hq.2

theorem consecutive_turn_sign (F : ℝ→ℝ) (hcont : Continuous F) (t s d e : ℝ)
    (hts : t<s) (hdt : HasDerivAt F d t) (hds : HasDerivAt F e s)
    (ht0 : F t=0) (hs0 : F s=0) (hn : d≠0) (hne : e≠0)
    (hno : ∀ q∈Ioo t s,F q≠0) :
    (0<d → e<0 ∧ ∀ q∈Ioo t s,0<F q) ∧
      (d<0 → 0<e ∧ ∀ q∈Ioo t s,F q<0) := by
  obtain ⟨δ,hδ,hside⟩ := signed_deriv_sides F t d hdt ht0 hn
  obtain ⟨η,hη,hnside⟩ := signed_deriv_sides F s e hds hs0 hne
  let r := min (δ/2) ((s-t)/2)
  let p := t+r
  have hr : 0<r := lt_min (by positivity) (by linarith)
  have hrδ : r<δ := (min_le_left _ _).trans_lt (by linarith)
  have hp : p∈Ioo t s := by
    refine ⟨by dsimp [p]; linarith,?_⟩
    have hh := min_le_right (δ/2) ((s-t)/2)
    dsimp [p]
    linarith
  have hpos : 0<d → ∀ q∈Ioo t s,0<F q := by
    intro hdpos q hq
    have hFp := (hside r hr hrδ).1 hdpos |>.2
    change 0<F p at hFp
    by_contra! hFq
    rcases le_total p q with h|h
    · obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc' h hcont.continuousOn ⟨hFq,le_of_lt hFp⟩
      exact hno z ⟨hp.1.trans_le hz.1,hz.2.trans_lt hq.2⟩ hz0
    · obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc h hcont.continuousOn ⟨hFq,le_of_lt hFp⟩
      exact hno z ⟨hq.1.trans_le hz.1,hz.2.trans_lt hp.2⟩ hz0
  have hneg : d<0 → ∀ q∈Ioo t s,F q<0 := by
    intro hdneg q hq
    have hFp := (hside r hr hrδ).2 hdneg |>.2
    change F p<0 at hFp
    by_contra! hFq
    rcases le_total p q with h|h
    · obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc h hcont.continuousOn ⟨le_of_lt hFp,hFq⟩
      exact hno z ⟨hp.1.trans_le hz.1,hz.2.trans_lt hq.2⟩ hz0
    · obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc' h hcont.continuousOn ⟨le_of_lt hFp,hFq⟩
      exact hno z ⟨hq.1.trans_le hz.1,hz.2.trans_lt hp.2⟩ hz0
  let r' := min (η/2) ((s-t)/2)
  let p' := s-r'
  have hr' : 0<r' := lt_min (by positivity) (by linarith)
  have hrη : r'<η := (min_le_left _ _).trans_lt (by linarith)
  have hp' : p'∈Ioo t s := by
    refine ⟨?_,by dsimp [p']; linarith⟩
    have hh := min_le_right (η/2) ((s-t)/2)
    dsimp [p']
    linarith
  constructor
  · intro hdpos
    refine ⟨?_,hpos hdpos⟩
    by_contra! he
    have he' := lt_of_le_of_ne he (Ne.symm hne)
    exact (not_lt_of_ge (le_of_lt (hpos hdpos p' hp'))) ((hnside r' hr' hrη).1 he').1
  · intro hdneg
    refine ⟨?_,hneg hdneg⟩
    by_contra! he
    have he' := lt_of_le_of_ne he hne
    exact (not_lt_of_ge (le_of_lt ((hnside r' hr' hrη).2 he').1)) (hneg hdneg p' hp')

#print axioms signed_deriv_sides
#print axioms first_later_turn
#print axioms consecutive_turn_sign
end
end SevenHomoclinic
