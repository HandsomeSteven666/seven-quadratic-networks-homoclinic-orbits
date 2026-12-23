import OscillationSaddle
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

structure RestoringData (u : ℝ→(ℝ×ℝ)) (m : ℝ) : Prop where
  cont : Continuous u
  positive : ∀ t,0<(u t).2
  dY : ∀ t,HasDerivAt (fun q=>(u q).2) ((u t).2*heightGap (u t)) t
  diffH : ∀ t,DifferentiableAt ℝ (fun q=>heightGap (u q)) t
  turning : ∀ t,heightGap (u t)=0 →
    ((u t).2<m ∧ 0<deriv (fun q=>heightGap (u q)) t) ∨
    (m<(u t).2 ∧ deriv (fun q=>heightGap (u q)) t<0)

theorem restoring_endpoint (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A) (hε : 0<ε)
    (u : ℝ→(ℝ×ℝ)) (hu : regularEndpoint a b A ε ξ u) :
    RestoringData u (Sy b) :=
  ⟨endpoint_cont hu,fun t=>hε.trans_le (hu t).1.2.2.1,
    fun t=>(hu t).2.1.snd,
    fun t=>(heightGap_deriv a b A u (fun t=>(hu t).2.1) t).differentiableAt,
    endpoint_turning_sign a b A ε ξ ha hb hA u hu⟩

theorem restoring_reverse {u : ℝ→(ℝ×ℝ)} {m : ℝ} (h : RestoringData u m) :
    RestoringData (reversedReflect u) m := by
  have hc := h.cont.comp continuous_neg
  have hcont : Continuous (reversedReflect u) := by
    unfold reversedReflect reflectHeight
    exact (((continuous_const.mul hc.snd).add continuous_const).sub hc.fst).prodMk hc.snd
  have hdH (t : ℝ) : HasDerivAt (fun q=>heightGap (reversedReflect u q))
      (deriv (fun q=>heightGap (u q)) (-t)) t := by
    have hd : HasDerivAt (fun q : ℝ=>-q) (-1) t := (hasDerivAt_id t).neg
    have hh := ((h.diffH (-t)).hasDerivAt.comp t hd).neg
    convert hh using 1
    · funext q
      unfold reversedReflect
      rw [reflect_gap]
      rfl
    · ring
  refine ⟨hcont,fun t=>h.positive (-t),?_,fun t=>(hdH t).differentiableAt,?_⟩
  · intro t
    have ht : HasDerivAt (fun q : ℝ=>-q) (-1) t := (hasDerivAt_id t).neg
    have hh := (h.dY (-t)).comp t ht
    convert hh using 1
    unfold reversedReflect
    rw [reflect_gap]
    change (u (-t)).2 * (-heightGap (u (-t))) = _
    ring
  · intro t ht
    unfold reversedReflect at ht
    rw [reflect_gap,neg_eq_zero] at ht
    have hh := h.turning (-t) ht
    rw [(hdH t).deriv]
    exact hh

theorem restoring_ascending {u : ℝ→(ℝ×ℝ)} {m : ℝ} (h : RestoringData u m)
    (s t : ℝ) (hst : s<t)
    (hs : heightGap (u s)=0) (ht : heightGap (u t)=0)
    (hpos : ∀ q∈Ioo s t,0<heightGap (u q)) :
    ∃ C : AscendingArc u,C.s=s ∧ C.t=t := by
  have hmono : StrictMonoOn (fun q=>(u q).2) (Icc s t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc s t) h.cont.snd.continuousOn
    intro q hq
    rw [interior_Icc] at hq
    rw [(h.dY q).deriv]
    exact mul_pos (h.positive q) (hpos q hq)
  exact ⟨⟨s,t,hst,hmono,h.cont,hs,ht,hpos⟩,rfl,rfl⟩

theorem restoring_descending {u : ℝ→(ℝ×ℝ)} {m : ℝ} (h : RestoringData u m)
    (s t : ℝ) (hst : s<t)
    (hs : heightGap (u s)=0) (ht : heightGap (u t)=0)
    (hneg : ∀ q∈Ioo s t,heightGap (u q)<0) :
    ∃ C : DescendingArc u,C.s=s ∧ C.t=t := by
  have hmono : StrictAntiOn (fun q=>(u q).2) (Icc s t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc s t) h.cont.snd.continuousOn
    intro q hq
    rw [interior_Icc] at hq
    rw [(h.dY q).deriv]
    exact mul_neg_of_pos_of_neg (h.positive q) (hneg q hq)
  exact ⟨⟨s,t,hst,hmono,h.cont,hs,ht,hneg⟩,rfl,rfl⟩

theorem restoring_H_cont {u : ℝ→(ℝ×ℝ)} {m : ℝ} (h : RestoringData u m) :
    Continuous (fun q=>heightGap (u q)) := by
  unfold heightGap
  exact (h.cont.fst.sub h.cont.snd).sub continuous_const

theorem restoring_H_nonzero {u : ℝ→(ℝ×ℝ)} {m : ℝ} (h : RestoringData u m)
    (t : ℝ) (ht : heightGap (u t)=0) : deriv (fun q=>heightGap (u q)) t≠0 := by
  rcases h.turning t ht with h|h
  · exact ne_of_gt h.2
  · exact ne_of_lt h.2

theorem restoring_next_turn {u : ℝ→(ℝ×ℝ)} {m : ℝ} (h : RestoringData u m)
    (t : ℝ) (haxis : heightGap (u t)=0)
    (hex : ∃ s>t,heightGap (u s)=0) :
    ∃ s>t,heightGap (u s)=0 ∧ ∀ q∈Ioo t s,heightGap (u q)≠0 :=
  first_later_turn _ (restoring_H_cont h) t _ (h.diffH t).hasDerivAt haxis
    (restoring_H_nonzero h t haxis) hex

theorem restoring_consecutive_signs {u : ℝ→(ℝ×ℝ)} {m : ℝ} (h : RestoringData u m)
    (s t : ℝ) (hst : s<t)
    (hs : heightGap (u s)=0) (ht : heightGap (u t)=0)
    (hno : ∀ q∈Ioo s t,heightGap (u q)≠0) :
    ((u s).2<m → m<(u t).2 ∧ ∀ q∈Ioo s t,0<heightGap (u q)) ∧
    (m<(u s).2 → (u t).2<m ∧ ∀ q∈Ioo s t,heightGap (u q)<0) := by
  let F := fun t=>heightGap (u t)
  have hsign := consecutive_turn_sign F (restoring_H_cont h) s t (deriv F s) (deriv F t)
    hst (h.diffH s).hasDerivAt (h.diffH t).hasDerivAt hs ht
    (restoring_H_nonzero h s hs) (restoring_H_nonzero h t ht) hno
  have hsSign := h.turning s hs
  have htSign := h.turning t ht
  constructor
  · intro h0
    have hp : 0<deriv F s := by
      rcases hsSign with h1|h1
      · exact h1.2
      · linarith [h1.1]
    obtain ⟨hn,hh⟩ := hsign.1 hp
    refine ⟨?_,hh⟩
    rcases htSign with h1|h1
    · linarith [h1.2]
    · exact h1.1
  · intro h0
    have hn : deriv F s<0 := by
      rcases hsSign with h1|h1
      · linarith [h1.1]
      · exact h1.2
    obtain ⟨hp,hh⟩ := hsign.2 hn
    refine ⟨?_,hh⟩
    rcases htSign with h1|h1
    · exact h1.1
    · linarith [h1.2]

#print axioms restoring_reverse
#print axioms restoring_ascending
#print axioms restoring_consecutive_signs
end
end SevenHomoclinic
