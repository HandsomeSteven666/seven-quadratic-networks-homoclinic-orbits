import EndpointOrbit
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def heightGap (z : ℝ×ℝ) := z.1-z.2-1

theorem heightGap_deriv (a b A : ℝ) (u : ℝ→(ℝ×ℝ))
    (hu : ∀ t,HasDerivAt u (normalField a b A (u t)) t) (t : ℝ) :
    HasDerivAt (fun t=>heightGap (u t))
      (f a b A (u t).1 (u t).2-g (u t).1 (u t).2) t := by
  have hx : HasDerivAt (fun t=>(u t).1) (f a b A (u t).1 (u t).2) t := (hu t).fst
  have hy : HasDerivAt (fun t=>(u t).2) (g (u t).1 (u t).2) t := (hu t).snd
  exact (hx.sub hy).sub_const 1

theorem heightGap_on_axis (a b A : ℝ) (z : ℝ×ℝ) (hz : heightGap z=0) :
    g z.1 z.2=0 ∧ f a b A z.1 z.2=A*(1-(a-1)*z.2)*(1-(b-1)*z.2) := by
  have he : z.1=z.2+1 := by unfold heightGap at hz; linarith
  unfold f g
  rw [he]
  constructor <;> ring

theorem endpoint_height_strict (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (u : ℝ→(ℝ×ℝ)) (hu : ∀ t,u t∈endpointK a b ε ξ ∧
      HasDerivAt u (normalField a b A (u t)) t ∧ normalField a b A (u t)≠0) (t : ℝ) :
    (u t).2<Sy a := by
  have hle := (hu t).1.2.2.2.1
  apply lt_of_le_of_ne hle
  intro he
  have hm : IsLocalMax (fun t=>(u t).2) t :=
    (isMaxOn_univ_iff.mpr (fun q=>((hu q).1.2.2.2.1).trans_eq he.symm)).isLocalMax (by simp)
  have hd : HasDerivAt (fun t=>(u t).2) (g (u t).1 (u t).2) t := (hu t).2.1.snd
  have hg := hd.deriv.symm.trans hm.deriv_eq_zero
  have hYpos : 0<Sy a := one_div_pos.mpr (sub_pos.mpr ha)
  have hz : heightGap (u t)=0 := by
    unfold g at hg
    unfold heightGap
    rw [he] at hg
    rw [he]
    exact (mul_eq_zero.mp hg).resolve_left (ne_of_gt hYpos)
  have hf := (heightGap_on_axis a b A (u t) hz).2
  rw [he] at hf
  have h0 : 1-(a-1)*Sy a=0 := by unfold Sy; field_simp [ne_of_gt (sub_pos.mpr ha)]
  rw [h0,mul_zero,zero_mul] at hf
  rw [←he] at hf
  exact (hu t).2.2 (Prod.ext hf hg)

theorem endpoint_turning_sign (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (u : ℝ→(ℝ×ℝ)) (hu : ∀ t,u t∈endpointK a b ε ξ ∧
      HasDerivAt u (normalField a b A (u t)) t ∧ normalField a b A (u t)≠0)
    (t : ℝ) (haxis : heightGap (u t)=0) :
    ((u t).2<Sy b ∧ 0<deriv (fun t=>heightGap (u t)) t) ∨
      (Sy b<(u t).2 ∧ deriv (fun t=>heightGap (u t)) t<0) := by
  have hy := endpoint_height_strict a b A ε ξ ha hb hA u hu t
  have hs := heightGap_on_axis a b A (u t) haxis
  rw [(heightGap_deriv a b A u (fun t=>(hu t).2.1) t).deriv,hs.1,sub_zero,hs.2]
  have h1 : 0<1-(a-1)*(u t).2 := by
    have hh := (lt_div_iff₀ (sub_pos.mpr ha)).mp hy
    linarith
  rcases lt_trichotomy (u t).2 (Sy b) with h|h|h
  · left
    have h2 : 0<1-(b-1)*(u t).2 := by
      have hh := (lt_div_iff₀ (sub_pos.mpr (ha.trans hb))).mp h
      linarith
    exact ⟨h,mul_pos (mul_pos hA h1) h2⟩
  · exfalso
    have hf := hs.2
    rw [h] at hf
    have h0 : 1-(b-1)*Sy b=0 := by unfold Sy; field_simp [ne_of_gt (sub_pos.mpr (ha.trans hb))]
    rw [h0,mul_zero] at hf
    rw [←h] at hf
    exact (hu t).2.2 (Prod.ext hf hs.1)
  · right
    have h2 : 1-(b-1)*(u t).2<0 := by
      have hh := (div_lt_iff₀ (sub_pos.mpr (ha.trans hb))).mp h
      linarith
    exact ⟨h,mul_neg_of_pos_of_neg (mul_pos hA h1) h2⟩

theorem endpoint_height_deriv_sign (a b A ε ξ : ℝ) (hε : 0<ε)
    (u : ℝ→(ℝ×ℝ)) (hu : ∀ t,u t∈endpointK a b ε ξ ∧
      HasDerivAt u (normalField a b A (u t)) t) (t : ℝ) :
    (0<deriv (fun t=>(u t).2) t ↔ 0<heightGap (u t)) ∧
      (deriv (fun t=>(u t).2) t<0 ↔ heightGap (u t)<0) := by
  have hd : HasDerivAt (fun t=>(u t).2) (g (u t).1 (u t).2) t := (hu t).2.snd
  rw [hd.deriv]
  have hp : 0<(u t).2 := hε.trans_le (hu t).1.2.2.1
  unfold g heightGap
  refine ⟨mul_pos_iff_of_pos_left hp,?_⟩
  constructor
  · intro h
    exact ((mul_neg_iff.mp h).resolve_right (fun hh=>(not_lt_of_ge (le_of_lt hp)) hh.1)).2
  · exact mul_neg_of_pos_of_neg hp

#print axioms endpoint_height_strict
#print axioms endpoint_turning_sign
#print axioms endpoint_height_deriv_sign
end
end SevenHomoclinic
