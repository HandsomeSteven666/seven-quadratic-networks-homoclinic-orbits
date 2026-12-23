import TurningTimes
import Descending
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def regularEndpoint (a b A ε ξ : ℝ) (u : ℝ→(ℝ×ℝ)) : Prop :=
    ∀ t,u t∈endpointK a b ε ξ ∧ HasDerivAt u (normalField a b A (u t)) t ∧
      normalField a b A (u t)≠0

theorem endpoint_cont {a b A ε ξ : ℝ} {u : ℝ→(ℝ×ℝ)} (hu : regularEndpoint a b A ε ξ u) :
    Continuous u := continuous_iff_continuousAt.mpr (fun t=>(hu t).2.1.continuousAt)

theorem endpoint_H_cont {a b A ε ξ : ℝ} {u : ℝ→(ℝ×ℝ)} (hu : regularEndpoint a b A ε ξ u) :
    Continuous (fun t=>heightGap (u t)) := by
  have hc := endpoint_cont hu
  unfold heightGap
  exact (hc.fst.sub hc.snd).sub continuous_const

theorem actual_ascending_arc (a b A ε ξ : ℝ) (hε : 0<ε) (u : ℝ→(ℝ×ℝ))
    (hu : regularEndpoint a b A ε ξ u) (s t : ℝ) (hst : s<t)
    (hs : heightGap (u s)=0) (ht : heightGap (u t)=0)
    (hpos : ∀ q∈Ioo s t,0<heightGap (u q)) :
    ∃ C : AscendingArc u,C.s=s ∧ C.t=t := by
  have hmono : StrictMonoOn (fun q=>(u q).2) (Icc s t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc s t) (endpoint_cont hu).snd.continuousOn
    intro q hq
    rw [interior_Icc] at hq
    exact (endpoint_height_deriv_sign a b A ε ξ hε u (fun t=>⟨(hu t).1,(hu t).2.1⟩) q).1.mpr (hpos q hq)
  exact ⟨⟨s,t,hst,hmono,endpoint_cont hu,hs,ht,hpos⟩,rfl,rfl⟩

theorem actual_descending_arc (a b A ε ξ : ℝ) (hε : 0<ε) (u : ℝ→(ℝ×ℝ))
    (hu : regularEndpoint a b A ε ξ u) (s t : ℝ) (hst : s<t)
    (hs : heightGap (u s)=0) (ht : heightGap (u t)=0)
    (hneg : ∀ q∈Ioo s t,heightGap (u q)<0) :
    ∃ C : DescendingArc u,C.s=s ∧ C.t=t := by
  have hmono : StrictAntiOn (fun q=>(u q).2) (Icc s t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc s t) (endpoint_cont hu).snd.continuousOn
    intro q hq
    rw [interior_Icc] at hq
    exact (endpoint_height_deriv_sign a b A ε ξ hε u (fun t=>⟨(hu t).1,(hu t).2.1⟩) q).2.mpr (hneg q hq)
  exact ⟨⟨s,t,hst,hmono,endpoint_cont hu,hs,ht,hneg⟩,rfl,rfl⟩

theorem endpoint_H_deriv_nonzero (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (u : ℝ→(ℝ×ℝ)) (hu : regularEndpoint a b A ε ξ u)
    (t : ℝ) (haxis : heightGap (u t)=0) :
    deriv (fun t=>heightGap (u t)) t≠0 := by
  rcases endpoint_turning_sign a b A ε ξ ha hb hA u hu t haxis with h|h
  · exact ne_of_gt h.2
  · exact ne_of_lt h.2

theorem next_endpoint_turn (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (u : ℝ→(ℝ×ℝ)) (hu : regularEndpoint a b A ε ξ u)
    (t : ℝ) (haxis : heightGap (u t)=0)
    (hex : ∃ s>t,heightGap (u s)=0) :
    ∃ s>t,heightGap (u s)=0 ∧ ∀ q∈Ioo t s,heightGap (u q)≠0 := by
  let F := fun t=>heightGap (u t)
  have hd := heightGap_deriv a b A u (fun t=>(hu t).2.1) t
  have hnd : deriv F t≠0 := endpoint_H_deriv_nonzero a b A ε ξ ha hb hA u hu t haxis
  have hd' : HasDerivAt F (deriv F t) t := by rw [hd.deriv]; exact hd
  exact first_later_turn F (endpoint_H_cont hu) t (deriv F t) hd' haxis hnd hex

theorem consecutive_endpoint_signs (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (u : ℝ→(ℝ×ℝ)) (hu : regularEndpoint a b A ε ξ u) (s t : ℝ) (hst : s<t)
    (hs : heightGap (u s)=0) (ht : heightGap (u t)=0)
    (hno : ∀ q∈Ioo s t,heightGap (u q)≠0) :
    ((u s).2<Sy b → Sy b<(u t).2 ∧ ∀ q∈Ioo s t,0<heightGap (u q)) ∧
    (Sy b<(u s).2 → (u t).2<Sy b ∧ ∀ q∈Ioo s t,heightGap (u q)<0) := by
  let F := fun t=>heightGap (u t)
  have hd (r : ℝ) : HasDerivAt F (deriv F r) r := by
    have h := heightGap_deriv a b A u (fun t=>(hu t).2.1) r
    rw [h.deriv]
    exact h
  have hsign := consecutive_turn_sign F (endpoint_H_cont hu) s t (deriv F s) (deriv F t)
    hst (hd s) (hd t) hs ht
    (endpoint_H_deriv_nonzero a b A ε ξ ha hb hA u hu s hs)
    (endpoint_H_deriv_nonzero a b A ε ξ ha hb hA u hu t ht) hno
  have hsSign := endpoint_turning_sign a b A ε ξ ha hb hA u hu s hs
  have htSign := endpoint_turning_sign a b A ε ξ ha hb hA u hu t ht
  constructor
  · intro h
    have hp : 0<deriv F s := by
      rcases hsSign with h1|h1
      · exact h1.2
      · linarith [h1.1]
    obtain ⟨hn,hh⟩ := hsign.1 hp
    refine ⟨?_,hh⟩
    rcases htSign with h1|h1
    · linarith [h1.2]
    · exact h1.1
  · intro h
    have hn : deriv F s<0 := by
      rcases hsSign with h1|h1
      · linarith [h1.1]
      · exact h1.2
    obtain ⟨hp,hh⟩ := hsign.2 hn
    refine ⟨?_,hh⟩
    rcases htSign with h1|h1
    · exact h1.1
    · linarith [h1.2]

#print axioms actual_ascending_arc
#print axioms actual_descending_arc
#print axioms next_endpoint_turn
#print axioms consecutive_endpoint_signs
end
end SevenHomoclinic
