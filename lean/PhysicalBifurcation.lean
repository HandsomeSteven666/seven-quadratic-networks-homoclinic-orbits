import OriginalNetwork
open Filter
namespace SevenHomoclinic
noncomputable section

/-- Actual nonconstant positive periodic solution of a general planar field. -/
structure PhysicalPeriodic (F G : ℝ→ℝ→ℝ) where
  X : ℝ→ℝ
  Y : ℝ→ℝ
  T : ℝ
  posT : 0<T
  periodicX : Function.Periodic X T
  periodicY : Function.Periodic Y T
  positiveX : ∀ t,0<X t
  positiveY : ∀ t,0<Y t
  dX : ∀ t,HasDerivAt X (F (X t) (Y t)) t
  dY : ∀ t,HasDerivAt Y (G (X t) (Y t)) t
  nonconstant : ∃ t,X t≠X 0 ∨ Y t≠Y 0

def physicalCycle (r s c h q : ℝ) : Prop :=
  Nonempty (PhysicalPeriodic
    (physF c (2*r*h/(3*q)) 1 (1/(3*s*h)))
    (physG r s 1 1 (1/(3*s*h))))

theorem physical_cycle_iff_normalized (r s c h q : ℝ) (hr : 0<r) (hs : 0<s)
    (hh : 0<h) (hq : 0<q) (hc : r*c=q*s) :
    physicalCycle r s c h q ↔ cycleExists (3*q/2) (3*q) (2*h/(3*q)) := by
  have hrr := ne_of_gt hr
  have hhh : 3*h≠0 := by positivity
  constructor
  · rintro ⟨p⟩
    let X := fun t=>r*p.X t
    let Y := fun t=>p.Y t/(3*h)
    have dX (t : ℝ) : HasDerivAt X (f (3*q/2) (3*q) (2*h/(3*q)) (X t) (Y t)) t := by
      have hd := (p.dX t).const_mul r
      have he := rate_family_F r s c h q (p.X t) (p.Y t) hrr (ne_of_gt hs) (ne_of_gt hh) (ne_of_gt hq) hc
      exact he ▸ hd
    have dY (t : ℝ) : HasDerivAt Y (g (X t) (Y t)) t := by
      have hd := (p.dY t).div_const (3*h)
      have he := rate_family_G r s h (p.X t) (p.Y t) (ne_of_gt hs) (ne_of_gt hh)
      exact he ▸ hd
    let v : PositivePeriodic (3*q/2) (3*q) (2*h/(3*q)) :=
      ⟨X,Y,p.T,p.posT,fun t=>congrArg (fun x=>r*x) (p.periodicX t),
        fun t=>congrArg (fun y=>y/(3*h)) (p.periodicY t),
        fun t=>mul_pos hr (p.positiveX t),fun t=>div_pos (p.positiveY t) (by positivity),dX,dY⟩
    refine ⟨v,?_⟩
    obtain ⟨t,ht⟩ := p.nonconstant
    refine ⟨t,?_⟩
    rcases ht with h|h
    · left
      intro he
      exact h (mul_left_cancel₀ hrr he)
    · right
      intro he
      exact h ((div_left_inj' hhh).mp he)
  · rintro ⟨p,hp⟩
    let X := fun t=>p.X t/r
    let Y := fun t=>3*h*p.Y t
    have dX (t : ℝ) : HasDerivAt X (physF c (2*r*h/(3*q)) 1 (1/(3*s*h)) (X t) (Y t)) t := by
      have he := rate_family_F r s c h q (X t) (Y t) hrr (ne_of_gt hs) (ne_of_gt hh) (ne_of_gt hq) hc
      have hX : r*X t=p.X t := by unfold X; field_simp
      have hY : Y t/(3*h)=p.Y t := by unfold Y; field_simp
      rw [hX,hY] at he
      convert (p.dX t).div_const r using 1
      apply (eq_div_iff hrr).mpr
      linear_combination he
    have dY (t : ℝ) : HasDerivAt Y (physG r s 1 1 (1/(3*s*h)) (X t) (Y t)) t := by
      have he := rate_family_G r s h (X t) (Y t) (ne_of_gt hs) (ne_of_gt hh)
      have hX : r*X t=p.X t := by unfold X; field_simp
      have hY : Y t/(3*h)=p.Y t := by unfold Y; field_simp
      rw [hX,hY] at he
      convert (p.dY t).const_mul (3*h) using 1
      simpa [mul_comm] using (div_eq_iff hhh).mp he
    refine ⟨⟨X,Y,p.T,p.posT,fun t=>congrArg (fun x=>x/r) (p.periodicX t),
      fun t=>congrArg (fun y=>3*h*y) (p.periodicY t),
      fun t=>div_pos (p.positiveX t) hr,fun t=>mul_pos (by positivity) (p.positiveY t),dX,dY,?_⟩⟩
    obtain ⟨t,ht⟩ := hp
    refine ⟨t,?_⟩
    rcases ht with h|h
    · left
      intro he
      exact h ((div_left_inj' hrr).mp he)
    · right
      intro he
      exact h (mul_left_cancel₀ hhh he)

theorem normalized_homoclinic_endpoint (a b : ℝ) (ha : 1<a) (hb : a<b) :
    ∃ A,EndpointData a b A ∧ Nonempty (PositiveHomoclinic (f a b A) g (Sx a) (Sy a)) := by
  obtain ⟨A,hA⟩ := first_right_cycle_endpoint_compact a b ha hb (hopf_start_unconditional a b ha hb)
    (right_persistence_of_no_bad_pair a b ha hb (no_bad_pair_unconditional a b ha hb))
  exact ⟨A,hA,saddle_termination_unconditional a b ha hb A hA⟩

/-- The original question asks about homoclinic bifurcations. This statement
locates an actual saddle connection at the endpoint of a family of positive
nonconstant periodic solutions in the same single physical-rate family.
It does not assert transversality or complete classification. -/
theorem original_seven_homoclinic_endpoint (n : Fin 7) :
    ∃ h : ℝ,1<h ∧ h≤(Real.sqrt (3*nq n)+Real.sqrt (3*nq n-1))^2 ∧
      (∀ h',1<h'→h'<h→physicalCycle (nr n) (ns n) (nc n) h' (nq n)) ∧
      ¬physicalCycle (nr n) (ns n) (nc n) h (nq n) ∧
      Nonempty (PositiveHomoclinic
        (physF (nc n) (2*nr n*h/(3*nq n)) 1 (1/(3*ns n*h)))
        (physG (nr n) (ns n) 1 1 (1/(3*ns n*h)))
        (Sx (3*nq n/2)/nr n) (3*h*Sy (3*nq n/2))) := by
  obtain ⟨hr,hs,_,hq⟩ := network_pos n
  have hq' : 0<nq n := by linarith
  let a := 3*nq n/2
  let b := 3*nq n
  have ha : 1<a := by unfold a; linarith
  have hb : a<b := by unfold a b; linarith
  obtain ⟨A,hA,horbit⟩ := normalized_homoclinic_endpoint a b ha hb
  let h := A*(b-a)
  have hh : 1<h := (div_lt_iff₀ (sub_pos.mpr hb)).mp hA.1
  have hbound : h≤nodeThreshold b := (le_div_iff₀ (sub_pos.mpr hb)).mp hA.2.1
  have he : 2*h/(3*nq n)=A := by
    apply (div_eq_iff (by positivity : 3*nq n≠0)).mpr
    unfold h a b
    ring
  refine ⟨h,hh,hbound,?_,?_,?_⟩
  · intro h' hh' hlt
    apply (physical_cycle_iff_normalized _ _ _ _ _ hr hs (by linarith) hq' (network_relation n)).mpr
    have h1 : hopfValue a b<2*h'/(3*nq n) := by
      unfold hopfValue a b
      have hd : 0<3*nq n-3*nq n/2 := by linarith
      apply (div_lt_iff₀ hd).mpr
      have he : 2*h'/(3*nq n)*(3*nq n-3*nq n/2)=h' := by field_simp [ne_of_gt hq']; ring
      rwa [he]
    have h2 : 2*h'/(3*nq n)<A := by
      rw [←he]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (by norm_num)) (by positivity)
    exact hA.2.2.1 _ h1 h2
  · intro hp
    have hh' := (physical_cycle_iff_normalized _ _ _ _ _ hr hs (by linarith : 0<h) hq' (network_relation n)).mp hp
    rw [he] at hh'
    exact hA.2.2.2.1 hh'
  · have hp : Nonempty (PositiveHomoclinic (f (3*nq n/2) (3*nq n) (2*h/(3*nq n))) g
        (Sx (3*nq n/2)) (Sy (3*nq n/2))) := by rwa [he]
    exact translate_orbit _ _ _ _ _ hr hs (by linarith) hq' (network_relation n) (Classical.choice hp)

#print axioms physical_cycle_iff_normalized
#print axioms normalized_homoclinic_endpoint
#print axioms original_seven_homoclinic_endpoint
end
end SevenHomoclinic
