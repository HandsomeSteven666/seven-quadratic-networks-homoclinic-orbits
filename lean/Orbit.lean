import Core
import Mathlib.Analysis.Calculus.Deriv.Mul

open Filter
open scoped Topology
namespace SevenHomoclinic
noncomputable section

/-- A genuine nonconstant trajectory on all real time, staying in the
positive quadrant and tending to the same point at both time ends. -/
structure PositiveHomoclinic (F G : ℝ → ℝ → ℝ) (sx sy : ℝ) where
  X : ℝ → ℝ
  Y : ℝ → ℝ
  positiveX : ∀ t, 0 < X t
  positiveY : ∀ t, 0 < Y t
  dX : ∀ t, HasDerivAt X (F (X t) (Y t)) t
  dY : ∀ t, HasDerivAt Y (G (X t) (Y t)) t
  Xtop : Tendsto X atTop (𝓝 sx)
  Xbot : Tendsto X atBot (𝓝 sx)
  Ytop : Tendsto Y atTop (𝓝 sy)
  Ybot : Tendsto Y atBot (𝓝 sy)
  distinct : ∃ t, X t ≠ sx ∨ Y t ≠ sy

/-- Positivity, distinctness, both time limits and actual differentiated ODE
solutions are preserved by the chosen physical-rate map. -/
theorem translate_orbit (r s c h q : ℝ) (hr : 0<r) (hs : 0<s) (hh : 0<h) (hq : 0<q)
    (hc : r*c=q*s)
    (p : PositiveHomoclinic
      (f (3*q/2) (3*q) (2*h/(3*q))) g (Sx (3*q/2)) (Sy (3*q/2))) :
    Nonempty (PositiveHomoclinic
      (physF c (2*r*h/(3*q)) 1 (1/(3*s*h)))
      (physG r s 1 1 (1/(3*s*h))) (Sx (3*q/2)/r) (3*h*Sy (3*q/2))) := by
  have hrr := ne_of_gt hr
  have hhh : 3*h ≠ 0 := by positivity
  refine ⟨⟨fun t => p.X t/r, fun t => 3*h*p.Y t,
    fun t => div_pos (p.positiveX t) hr, fun t => mul_pos (mul_pos (by norm_num) hh) (p.positiveY t),
    ?_, ?_, p.Xtop.div_const r, p.Xbot.div_const r,
    p.Ytop.const_mul (3*h), p.Ybot.const_mul (3*h), ?_⟩⟩
  · intro t
    have hd := (p.dX t).div_const r
    have he := rate_family_F r s c h q (p.X t/r) (3*h*p.Y t) hrr (ne_of_gt hs)
      (ne_of_gt hh) (ne_of_gt hq) hc
    have heX : r*(p.X t/r) = p.X t := by field_simp [hrr]
    have heY : (3*h*p.Y t)/(3*h) = p.Y t := by field_simp [hhh]
    rw [heX,heY] at he
    convert hd using 1
    apply (eq_div_iff hrr).mpr
    linear_combination he
  · intro t
    have hd := (p.dY t).const_mul (3*h)
    have he := rate_family_G r s h (p.X t/r) (3*h*p.Y t) (ne_of_gt hs) (ne_of_gt hh)
    have heX : r*(p.X t/r) = p.X t := by field_simp [hrr]
    have heY : (3*h*p.Y t)/(3*h) = p.Y t := by field_simp [hhh]
    rw [heX,heY] at he
    convert hd using 1
    simpa [mul_comm] using (div_eq_iff hhh).mp he
  · rcases p.distinct with ⟨t,he⟩
    refine ⟨t,?_⟩
    rcases he with he | he
    · left
      intro he'
      apply he
      exact (div_left_inj' hrr).mp he'
    · right
      intro he'
      exact he ((mul_left_cancel₀ hhh) he')

def network (n : Fin 7) : ℝ × ℝ × ℝ :=
  match n with
  | 0 => (1,2,2)
  | 1 => (1,2,3)
  | 2 => (1,1,2)
  | 3 => (2,2,1)
  | 4 => (2,2,2)
  | 5 => (2,2,3)
  | 6 => (2,1,2)

def nr (n : Fin 7) := (network n).1
def ns (n : Fin 7) := (network n).2.1
def nc (n : Fin 7) := (network n).2.2
def nq (n : Fin 7) := nr n * nc n / ns n

theorem network_pos (n : Fin 7) : 0<nr n ∧ 0<ns n ∧ 0<nc n ∧ 1≤nq n := by
  fin_cases n <;> norm_num [nr,ns,nc,nq,network]

theorem network_relation (n : Fin 7) : nr n * nc n = nq n * ns n := by
  have h := (network_pos n).2.1
  unfold nq
  field_simp

/-- Precisely stated normalized existence theorem required by the manuscript.
An explicit interface discharged by the unconditional theorem in SevenClosure. -/
def NormalizedExistence : Prop :=
  ∀ a b : ℝ, 1 < a → a < b →
    ∃ A : ℝ, 0 < A ∧ 1 < A*(b-a) ∧
      A*(b-a) ≤ (Real.sqrt b + Real.sqrt (b-1))^2 ∧
      Nonempty (PositiveHomoclinic (f a b A) g (Sx a) (Sy a))

theorem seven_networks_of_normalized (main : NormalizedExistence) (n : Fin 7) :
    ∃ h : ℝ, 1 < h ∧ h ≤ (Real.sqrt (3*nq n) + Real.sqrt (3*nq n-1))^2 ∧
      0 < 2*nr n*h/(3*nq n) ∧ 0 < 1/(3*ns n*h) ∧
      Nonempty (PositiveHomoclinic
        (physF (nc n) (2*nr n*h/(3*nq n)) 1 (1/(3*ns n*h)))
        (physG (nr n) (ns n) 1 1 (1/(3*ns n*h)))
        (Sx (3*nq n/2)/nr n) (3*h*Sy (3*nq n/2))) := by
  obtain ⟨hr,hs,hc,hq⟩ := network_pos n
  have hq' : 0 < nq n := by linarith
  have ha : 1 < 3*nq n/2 := by linarith
  have hb : 3*nq n/2 < 3*nq n := by linarith
  obtain ⟨A,hA,hlarge,hbound,⟨p⟩⟩ := main _ _ ha hb
  let h := A*(3*nq n-3*nq n/2)
  have hh : 0 < h := by
    dsimp [h]
    linarith only [hlarge]
  have hf : 2*h/(3*nq n) = A := by
    apply (div_eq_iff (show 3*nq n ≠ 0 by positivity)).mpr
    dsimp [h]
    ring
  refine ⟨h,hlarge,hbound,by positivity,by positivity,?_⟩
  have pp : PositiveHomoclinic (f (3*nq n/2) (3*nq n) (2*h/(3*nq n))) g
      (Sx (3*nq n/2)) (Sy (3*nq n/2)) := by rwa [hf]
  exact translate_orbit _ _ _ _ _ hr hs hh hq' (network_relation n) pp

#print axioms translate_orbit
#print axioms seven_networks_of_normalized
end
end SevenHomoclinic

