import ProjectiveTurns
open Set Filter
open scoped Topology
namespace SevenHomoclinic
noncomputable section

theorem cycle_gap_deriv_sign (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) (t : ℝ) :
    (0<heightGap (cycleTurnVec p t)→0<deriv (fun t=>(cycleTurnVec p t).2) t) ∧
    (heightGap (cycleTurnVec p t)<0→deriv (fun t=>(cycleTurnVec p t).2) t<0) ∧
    (heightGap (cycleTurnVec p t)=0↔deriv (fun t=>(cycleTurnVec p t).2) t=0) := by
  have h := cycle_projective_derivatives a b A ha hb hA p hn t
  dsimp only at h
  change _ ∧ _ ∧ (heightGap (cycleTurnVec p t)=0 ↔ deriv (cycleLogY p) t=0)
  have hder : deriv (fun t=>(cycleTurnVec p t).2) t=
      cycleSpeed p t*(-projGamma (projEps a b) (cycleXi p t)) := h.2.2.deriv
  rw [hder,h.2.2.deriv,cycle_turn_gap]
  obtain ⟨hq,he,_,_,_,_,_,_⟩ := proj_parameters a b ha hb
  have hstrip := proj_path_strip a b (p.X t) (p.Y t) ha hb (p.positiveX t) (p.positiveY t)
    (periodic_strict_saddle_strip a b A ha hb hA p hn t)
  change -1<cycleXi p t ∧ projEps a b*cycleXi p t<1 at hstrip
  have hpos := h.1
  constructor
  · intro h
    have hxi : cycleXi p t<1 := by linarith
    have hg := gamma_sign (projEps a b) (cycleXi p t) he hstrip.1 hstrip.2 (ne_of_lt hxi)
    have hg' : projGamma (projEps a b) (cycleXi p t)<0 := by
      rcases mul_pos_iff.mp hg with h|h
      · linarith [h.2]
      · exact h.1
    exact mul_pos hpos (neg_pos.mpr hg')
  constructor
  · intro h
    have hxi : 1<cycleXi p t := by linarith
    have hg := gamma_sign (projEps a b) (cycleXi p t) he hstrip.1 hstrip.2 (ne_of_gt hxi)
    have hg' : 0<projGamma (projEps a b) (cycleXi p t) := by
      rcases mul_pos_iff.mp hg with h|h
      · exact h.1
      · linarith [h.2]
    exact mul_neg_of_pos_of_neg hpos (neg_neg_of_pos hg')
  · constructor
    · intro h
      have hxi : cycleXi p t=1 := by linarith
      rw [hxi,show projGamma (projEps a b) 1=0 by unfold projGamma; ring_nf,neg_zero,mul_zero]
    · intro hh
      have hg : projGamma (projEps a b) (cycleXi p t)=0 :=
        neg_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt hpos))
      by_contra! hn
      have hxi : cycleXi p t≠1 := by intro he; exact hn (by rw [he]; norm_num)
      have hh := gamma_sign (projEps a b) (cycleXi p t) he hstrip.1 hstrip.2 hxi
      rw [hg,zero_mul] at hh
      exact (lt_irrefl 0) hh

theorem cycle_ascending_arc (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) (s t : ℝ)
    (hst : s<t) (hs : heightGap (cycleTurnVec p s)=0) (ht : heightGap (cycleTurnVec p t)=0)
    (hpos : ∀ r∈Ioo s t,0<heightGap (cycleTurnVec p r)) :
    ∃ C : AscendingArc (cycleTurnVec p),C.s=s ∧ C.t=t := by
  have hc := cycle_turn_cont a b A ha hb hA p hn
  have hmono : StrictMonoOn (fun t=>(cycleTurnVec p t).2) (Icc s t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc s t) hc.snd.continuousOn
    intro r hr
    rw [interior_Icc] at hr
    exact (cycle_gap_deriv_sign a b A ha hb hA p hn r).1 (hpos r hr)
  exact ⟨⟨s,t,hst,hmono,hc,hs,ht,hpos⟩,rfl,rfl⟩

theorem cycle_descending_arc (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) (s t : ℝ)
    (hst : s<t) (hs : heightGap (cycleTurnVec p s)=0) (ht : heightGap (cycleTurnVec p t)=0)
    (hneg : ∀ r∈Ioo s t,heightGap (cycleTurnVec p r)<0) :
    ∃ C : DescendingArc (cycleTurnVec p),C.s=s ∧ C.t=t := by
  have hc := cycle_turn_cont a b A ha hb hA p hn
  have hmono : StrictAntiOn (fun t=>(cycleTurnVec p t).2) (Icc s t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc s t) hc.snd.continuousOn
    intro r hr
    rw [interior_Icc] at hr
    exact (cycle_gap_deriv_sign a b A ha hb hA p hn r).2.1 (hneg r hr)
  exact ⟨⟨s,t,hst,hmono,hc,hs,ht,hneg⟩,rfl,rfl⟩

theorem cycle_consecutive_turns (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) (s t : ℝ)
    (hst : s<t) (hs : heightGap (cycleTurnVec p s)=0) (ht : heightGap (cycleTurnVec p t)=0)
    (hno : ∀ r∈Ioo s t,heightGap (cycleTurnVec p r)≠0) :
    ((cycleTurnVec p s).2<0 → 0<(cycleTurnVec p t).2 ∧ ∀ r∈Ioo s t,0<heightGap (cycleTurnVec p r)) ∧
    (0<(cycleTurnVec p s).2 → (cycleTurnVec p t).2<0 ∧ ∀ r∈Ioo s t,heightGap (cycleTurnVec p r)<0) := by
  let H := fun t=>heightGap (cycleTurnVec p t)
  have hc : Continuous H := by unfold H heightGap; exact ((cycle_turn_cont a b A ha hb hA p hn).fst.sub (cycle_turn_cont a b A ha hb hA p hn).snd).sub continuous_const
  have hd (t : ℝ) : HasDerivAt H (deriv H t) t :=
    (cycle_turn_deriv a b A ha hb hA p hn t).differentiableAt.hasDerivAt
  have hsSign := cycle_turn_sign a b A ha hb hA p hn s hs
  have htSign := cycle_turn_sign a b A ha hb hA p hn t ht
  have hsn : deriv H s≠0 := by rcases hsSign with h|h; exact ne_of_gt h.2; exact ne_of_lt h.2
  have htn : deriv H t≠0 := by rcases htSign with h|h; exact ne_of_gt h.2; exact ne_of_lt h.2
  have hh := consecutive_turn_sign H hc s t (deriv H s) (deriv H t) hst (hd s) (hd t) hs ht hsn htn hno
  constructor
  · intro h
    have hs' : 0<deriv H s := by rcases hsSign with hs|hs; exact hs.2; linarith [hs.1]
    obtain ⟨hneg,hpos⟩ := hh.1 hs'
    refine ⟨?_,hpos⟩
    rcases htSign with ht|ht
    · linarith [ht.2]
    · exact ht.1
  · intro h
    have hs' : deriv H s<0 := by rcases hsSign with hs|hs; linarith [hs.1]; exact hs.2
    obtain ⟨hpos,hneg⟩ := hh.2 hs'
    refine ⟨?_,hneg⟩
    rcases htSign with ht|ht
    · exact ht.1
    · linarith [ht.2]

#print axioms cycle_gap_deriv_sign
#print axioms cycle_ascending_arc
#print axioms cycle_descending_arc
#print axioms cycle_consecutive_turns
end
end SevenHomoclinic
