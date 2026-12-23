import Kappa
open Set Filter
namespace SevenHomoclinic
noncomputable section

def parameterField (a b : ℝ) (z : ℝ×ℝ) : ℝ×ℝ := ((z.1-a*z.2)*(z.1-b*z.2),0)
def shiftVector (A k : ℝ) (z : ℝ×ℝ) : ℝ×ℝ := (-k/A) • z
def shiftDeriv (a b A k k' : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (-k/A) • normalField a b A z + (k'*f a b A z.1 z.2/(A*z.1)) • z

theorem corrected_parameter_det_formula (a b A k k' X Y : ℝ) (hA : A≠0) (hX : X≠0) :
    det2 (normalField a b A (X,Y))
      (parameterField a b (X,Y)+nJacApply a b A (X,Y) (shiftVector A k (X,Y))-
        shiftDeriv a b A k k' (X,Y))=
    -(f a b A X Y/A)*Y*(k+(1-k')*(X-Y-1)+k'*f a b A X Y/X) := by
  unfold det2 normalField parameterField nJacApply nJac11 nJac12 nJac21 nJac22
    shiftVector shiftDeriv
  unfold normalField f g
  dsimp
  field_simp [hA,hX]
  ring

theorem projective_XY_identity (a b X Y : ℝ) (ha : 1<a) (hb : a<b) (hX : 0<X) :
    X-Y-1=Real.exp (-projLogY (projQ a b) (projC a b) X)-1+
      X*projEps a b/(2*projQ a b)*(projXi (projQ a b) (projEps a b) X Y-1) := by
  obtain ⟨hq,he,_,_,hC,_,_,_⟩ := proj_parameters a b ha hb
  rw [Real.exp_neg]
  unfold projLogY
  rw [Real.exp_log (div_pos (mul_pos (by norm_num) hq) (mul_pos hC hX))]
  unfold projC projD projXi
  field_simp [ne_of_gt hq,ne_of_gt he,ne_of_gt hC,ne_of_gt hX]
  ring

theorem projective_f_identity (a b A X Y : ℝ) (ha : 1<a) (hb : a<b) (hX : 0<X) :
    f a b A X Y/X =
      A*(b-a)*projEps a b*X/(4*projQ a b)*
        ((projXi (projQ a b) (projEps a b) X Y)^2-1) := by
  have hs : a+b≠0 := by linarith
  have hA : a≠0 := by linarith
  have hB : b≠0 := by linarith
  have hd : b-a≠0 := ne_of_gt (sub_pos.mpr hb)
  unfold projXi projQ projEps f
  field_simp [hs,hA,hB,hd,ne_of_gt hX]
  ring

theorem corrected_parameter_det_sign (a b A X Y : ℝ) (ha : 1<a) (hb : a<b)
    (hA : 0<A) (hX : 0<X) (hY : 0<Y) (hXY : a*Y<X) :
    let ξ := projXi (projQ a b) (projEps a b) X Y
    let y := projLogY (projQ a b) (projC a b) X
    let z := (X,Y)
    let val := det2 (normalField a b A z)
      (parameterField a b z+nJacApply a b A z (shiftVector A (kappa y) z)-
        shiftDeriv a b A (kappa y) (kappaPrime y) z)
    val≤0 ∧ (ξ≠1→val<0) := by
  intro ξ y z val
  let e := projEps a b
  let q := projQ a b
  obtain ⟨hq,he,_,_,hC,_,_,_⟩ := proj_parameters a b ha hb
  have hstrip := proj_path_strip a b X Y ha hb hX hY hXY
  have hξ : -1<ξ := hstrip.1
  obtain ⟨hk,hk1⟩ := kappaPrime_bounds y
  have hf := projective_f_identity a b A X Y ha hb hX
  have hxy := projective_XY_identity a b X Y ha hb hX
  change f a b A X Y/X=A*(b-a)*e*X/(4*q)*(ξ^2-1) at hf
  change X-Y-1=Real.exp (-y)-1+X*e/(2*q)*(ξ-1) at hxy
  have heq : kappa y+(1-kappaPrime y)*(X-Y-1)+kappaPrime y*f a b A X Y/X =
      X*e/(2*q)*(ξ-1)*((1-kappaPrime y)+A*(b-a)*(ξ+1)/2*kappaPrime y) := by
    rw [hxy]
    have hff := hf
    have hh : kappaPrime y*f a b A X Y/X=kappaPrime y*(f a b A X Y/X) := by ring
    rw [hh,hff]
    calc
      _ = (kappa y+(1-kappaPrime y)*(Real.exp (-y)-1)) +
          (1-kappaPrime y)*(X*e/(2*q)*(ξ-1))+kappaPrime y*(A*(b-a)*e*X/(4*q)*(ξ^2-1)) := by ring
      _ = _ := by rw [kappa_identity y,zero_add]; ring
  have hfac : 0<(1-kappaPrime y)+A*(b-a)*(ξ+1)/2*kappaPrime y :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hk1)
      (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hb.le)) (by linarith)) (by norm_num)) hk.le)
  have hcoef : 0<X*e/(2*q) := div_pos (mul_pos hX he) (mul_pos (by norm_num) hq)
  have hfprod : f a b A X Y*(ξ-1)=
      A*(b-a)*e*X/(4*q)*X*(ξ+1)*(ξ-1)^2 := by
    have hh := (div_eq_iff (ne_of_gt hX)).mp hf
    rw [hh]
    ring
  have hnon : 0≤f a b A X Y*(ξ-1) := by
    rw [hfprod]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hb.le)) he.le) hX.le) (by positivity)) hX.le)
      (by linarith)) (sq_nonneg _)
  have hstrict (h : ξ≠1) : 0<f a b A X Y*(ξ-1) := by
    rw [hfprod]
    exact mul_pos (mul_pos (mul_pos (div_pos
      (mul_pos (mul_pos (mul_pos hA (sub_pos.mpr hb)) he) hX) (by positivity)) hX)
      (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  have hv : val=-(Y/A*(X*e/(2*q))*(f a b A X Y*(ξ-1)))*
      ((1-kappaPrime y)+A*(b-a)*(ξ+1)/2*kappaPrime y) := by
    unfold val z
    rw [corrected_parameter_det_formula a b A _ _ X Y (ne_of_gt hA) (ne_of_gt hX),heq]
    ring
  rw [hv]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg
    (mul_nonneg (div_nonneg hY.le hA.le) hcoef.le) hnon)) hfac.le,
    fun h=>mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos (div_pos hY hA) hcoef) (hstrict h))) hfac⟩

#print axioms corrected_parameter_det_formula
#print axioms corrected_parameter_det_sign
end
end SevenHomoclinic
