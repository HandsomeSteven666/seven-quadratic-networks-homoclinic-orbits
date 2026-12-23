import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Filter

namespace SevenHomoclinic
noncomputable section

def f (a b A x y : ℝ) : ℝ := A * (x-a*y)*(x-b*y)
def g (x y : ℝ) : ℝ := y*(x-y-1)

def physF (c k1 k2 k4 x y : ℝ) : ℝ := k1*x*x-k2*x*y+c*k4*y*y
def physG (r s k2 k3 k4 x y : ℝ) : ℝ := r*k2*x*y-k3*y-s*k4*y*y

def normalF (a B q X Y : ℝ) : ℝ := a*X^2-B*X*Y+q*B*Y^2

theorem normalization_F (r s c k1 k2 k3 k4 x y : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) (h2 : k2 ≠ 0) (h3 : k3 ≠ 0) (h4 : k4 ≠ 0) :
    (r*k2/k3/k3) * physF c k1 k2 k4 x y =
    normalF (k1/(r*k2)) (k2/(s*k4)) (r*c/s) (r*k2/k3*x) (s*k4/k3*y) := by
  unfold physF normalF
  field_simp
  ring

theorem normalization_G (r s k2 k3 k4 x y : ℝ)
    (h3 : k3 ≠ 0) :
    (s*k4/k3/k3) * physG r s k2 k3 k4 x y =
    g (r*k2/k3*x) (s*k4/k3*y) := by
  unfold physG g
  field_simp
  ring

theorem normalize_inverse (r s a B : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (hB : B ≠ 0) :
    (r*a)/(r*1) = a ∧ 1/(s*(1/(s*B))) = B := by
  constructor <;> field_simp

theorem factorization (a b A X Y : ℝ) (hne : a+b ≠ 0) :
    normalF A (A*(a+b)) (a*b/(a+b)) X Y = f a b A X Y := by
  unfold normalF f
  field_simp
  ring

theorem rate_family_F (r s c h q x y : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) (hh : h ≠ 0) (hq : q ≠ 0)
    (hc : r*c=q*s) :
    r * physF c (2*r*h/(3*q)) 1 (1/(3*s*h)) x y =
    f (3*q/2) (3*q) (2*h/(3*q)) (r*x) (y/(3*h)) := by
  unfold physF f
  field_simp
  linear_combination (162*h^2*q^2*y^2) * hc

theorem rate_family_G (r s h x y : ℝ) (hs : s ≠ 0) (hh : h ≠ 0) :
    physG r s 1 1 (1/(3*s*h)) x y/(3*h) = g (r*x) (y/(3*h)) := by
  unfold physG g
  field_simp
  ring

def Sx (a : ℝ) := a/(a-1)
def Sy (a : ℝ) := 1/(a-1)

theorem saddle_coords (a : ℝ) (ha : 1 < a) :
    0 < Sx a ∧ 0 < Sy a ∧ Sx a = 1 + Sy a ∧ Sx a = a * Sy a := by
  have h : a-1 > 0 := by linarith
  unfold Sx Sy
  refine ⟨by positivity, by positivity, ?_, ?_⟩ <;> field_simp <;> ring

theorem equilibria (a b A x y : ℝ) (ha : 1 < a) (hb : a < b)
    (hA : 0 < A) (hy : 0 < y) :
    (f a b A x y = 0 ∧ g x y = 0) ↔
      (x = Sx a ∧ y = Sy a) ∨ (x = Sx b ∧ y = Sy b) := by
  have hb1 : 1<b := lt_trans ha hb
  constructor
  · rintro ⟨hx,hg⟩
    have hxy : x = y+1 := by
      unfold g at hg
      have hg' := (mul_eq_zero.mp hg).resolve_left (ne_of_gt hy)
      linarith
    unfold f at hx
    rcases (mul_eq_zero.mp hx) with h | h
    · rcases (mul_eq_zero.mp h) with h' | h'
      · exact False.elim ((ne_of_gt hA) h')
      · left
        have hae : a-1 ≠ 0 := by linarith
        have he : y*(a-1)=1 := by nlinarith
        have hy' : y=Sy a := (eq_div_iff hae).mpr he
        refine ⟨?_,hy'⟩
        rw [hy'] at hxy
        have hh := (saddle_coords a ha).2.2.1
        linarith
    · right
      have hbe : b-1 ≠ 0 := by linarith
      have he : y*(b-1)=1 := by nlinarith
      have hy' : y=Sy b := (eq_div_iff hbe).mpr he
      refine ⟨?_,hy'⟩
      rw [hy'] at hxy
      have hh := (saddle_coords b hb1).2.2.1
      linarith
  · intro h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨_,_,h1,h2⟩ := saddle_coords a ha
      constructor
      · unfold f; rw [h2]; ring
      · unfold g; rw [h1]; ring
    · obtain ⟨_,_,h1,h2⟩ := saddle_coords b hb1
      constructor
      · unfold f; rw [h2]; ring
      · unfold g; rw [h1]; ring

def Jxx (a b A x y : ℝ) := A*(2*x-(a+b)*y)
def Jxy (a b A x y : ℝ) := A*(-(a+b)*x+2*a*b*y)
def Jyx (y : ℝ) := y
def Jyy (x y : ℝ) := x-2*y-1
def traceJ (a b A x y : ℝ) := Jxx a b A x y + Jyy x y
def detJ (a b A x y : ℝ) := Jxx a b A x y * Jyy x y - Jxy a b A x y * Jyx y

theorem trace_saddle (a b A : ℝ) (ha : 1<a) :
    traceJ a b A (Sx a) (Sy a) = -(A*(b-a)+1)/(a-1) := by
  unfold traceJ Jxx Jyy Sx Sy
  field_simp [ne_of_gt (sub_pos.mpr ha)]
  ring

theorem det_saddle (a b A : ℝ) (ha : 1<a) :
    detJ a b A (Sx a) (Sy a) = -(A*(b-a))/(a-1) := by
  unfold detJ Jxx Jxy Jyx Jyy Sx Sy
  field_simp [ne_of_gt (sub_pos.mpr ha)]
  ring

theorem trace_focus (a b A : ℝ) (hb : 1<b) :
    traceJ a b A (Sx b) (Sy b) = (A*(b-a)-1)/(b-1) := by
  unfold traceJ Jxx Jyy Sx Sy
  field_simp [ne_of_gt (sub_pos.mpr hb)]
  ring

theorem det_focus (a b A : ℝ) (hb : 1<b) :
    detJ a b A (Sx b) (Sy b) = (A*(b-a))/(b-1) := by
  unfold detJ Jxx Jxy Jyx Jyy Sx Sy
  field_simp [ne_of_gt (sub_pos.mpr hb)]
  ring

theorem saddle_sign (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A) :
    traceJ a b A (Sx a) (Sy a) < 0 ∧ detJ a b A (Sx a) (Sy a) < 0 := by
  rw [trace_saddle _ _ _ ha, det_saddle _ _ _ ha]
  have hd : 0<b-a := sub_pos.mpr hb
  have ha' : 0<a-1 := sub_pos.mpr ha
  constructor
  · exact div_neg_of_neg_of_pos (by linarith [mul_pos hA hd]) ha'
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hA hd)) ha'

theorem focus_sign (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A) :
    0 < detJ a b A (Sx b) (Sy b) ∧
    (traceJ a b A (Sx b) (Sy b)=0 ↔ A=1/(b-a)) := by
  have hb' : 1 < b := lt_trans ha hb
  rw [trace_focus _ _ _ hb', det_focus _ _ _ hb']
  have hd : 0<b-a := sub_pos.mpr hb
  have hb'' : 0<b-1 := sub_pos.mpr hb'
  constructor
  · positivity
  · rw [div_eq_zero_iff]
    constructor
    · rintro (h|h)
      · apply (eq_div_iff (ne_of_gt hd)).mpr
        linarith
      · linarith
    · intro h
      left
      rw [h]
      field_simp

end
end SevenHomoclinic

