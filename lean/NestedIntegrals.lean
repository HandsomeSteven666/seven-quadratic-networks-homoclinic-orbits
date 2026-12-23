import ShiftedDamping
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open Set Filter MeasureTheory
namespace SevenHomoclinic
noncomputable section

theorem central_damping_compare (L R : ℝ) (f p q : ℝ→ℝ)
    (hLR : L<R)
    (hfp : IntervalIntegrable (fun x=>f x/p x) volume L R)
    (hfq : IntervalIntegrable (fun x=>f x/q x) volume L R)
    (hf : ∀ x∈Ioo L R,f x<0)
    (hp : ∀ x∈Ioo L R,0<p x)
    (hq : ∀ x∈Ioo L R,p x<q x) :
    (∫ x in L..R,f x/p x)<∫ x in L..R,f x/q x := by
  have hlt (x : ℝ) (hx : x∈Ioo L R) : f x/p x<f x/q x := by
    have hqpos := (hp x hx).trans (hq x hx)
    apply (div_lt_div_iff₀ (hp x hx) hqpos).mpr
    exact mul_lt_mul_of_neg_left (hq x hx) (hf x hx)
  apply intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOf_lt_ne_zero hLR.le hfp hfq
  · have hh : ∀ᵐ x ∂(volume.restrict (Ioo L R)),f x/p x≤f x/q x :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun x hx=>le_of_lt (hlt x hx))
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hh
    exact hh
  · have hsub : Ioo L R⊆{x | f x/p x<f x/q x} := fun x hx=>hlt x hx
    have hmeas : (volume.restrict (Ioc L R)) (Ioo L R)≠0 := by
      rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioc_self,
        Real.volume_Ioo]
      exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hLR)
    exact fun h=>hmeas (measure_mono_null hsub h)

theorem positive_graph_damping_compare (l L R r : ℝ) (f g : ℝ→ℝ)
    (hll : l≤L) (hLR : L≤R) (hrr : R≤r)
    (hf : IntervalIntegrable f volume L R)
    (hg : IntervalIntegrable g volume l r)
    (hpos : ∀ x∈Icc l r,0≤g x)
    (hord : ∀ x∈Icc L R,f x≤g x) :
    (∫ x in L..R,f x)≤∫ x in l..r,g x := by
  have hlr := hll.trans (hLR.trans hrr)
  have hg1 : IntervalIntegrable g volume l L := hg.mono_set (by rw [uIcc_of_le hll,uIcc_of_le hlr]; exact Icc_subset_Icc le_rfl (hLR.trans hrr))
  have hg2 : IntervalIntegrable g volume L R := hg.mono_set (by rw [uIcc_of_le hLR,uIcc_of_le hlr]; exact Icc_subset_Icc hll hrr)
  have hg3 : IntervalIntegrable g volume R r := hg.mono_set (by rw [uIcc_of_le hrr,uIcc_of_le hlr]; exact Icc_subset_Icc (hll.trans hLR) le_rfl)
  have h1 := intervalIntegral.integral_mono_on hLR hf hg2 hord
  have hn1 := intervalIntegral.integral_nonneg (μ:=volume) hll (fun x hx=>hpos x ⟨hx.1,hx.2.trans (hLR.trans hrr)⟩)
  have hn3 := intervalIntegral.integral_nonneg (μ:=volume) hrr (fun x hx=>hpos x ⟨(hll.trans hLR).trans hx.1,hx.2⟩)
  have he1 := intervalIntegral.integral_add_adjacent_intervals hg1 hg2
  have he2 := intervalIntegral.integral_add_adjacent_intervals (hg1.trans hg2) hg3
  linarith

#print axioms central_damping_compare
#print axioms positive_graph_damping_compare
end
end SevenHomoclinic
