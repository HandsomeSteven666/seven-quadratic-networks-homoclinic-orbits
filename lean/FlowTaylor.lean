import DetError
import ReturnNondegenerate
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem flow_time_taylor (B : BoundedField) (z : ℝ×ℝ) (s t : ℝ) :
    ‖B.flow z t-B.flow z s-(t-s) • B.F (B.flow z s)‖ ≤ (B.L:ℝ)*B.C*|t-s|^2 := by
  let F := fun q=>B.flow z q-B.flow z s-(q-s) • B.F (B.flow z s)
  have hC : 0≤B.C := (norm_nonneg _).trans (B.bounded z)
  have hF (q : ℝ) : HasDerivAt F (B.F (B.flow z q)-B.F (B.flow z s)) q := by
    have hs := ((hasDerivAt_id q).sub_const s).smul_const (B.F (B.flow z s))
    have hh := ((flow_deriv B z q).sub_const (B.flow z s)).sub hs
    simpa [F] using hh
  have hbound (q : ℝ) (hq : |q-s|≤|t-s|) :
      ‖B.F (B.flow z q)-B.F (B.flow z s)‖≤(B.L:ℝ)*B.C*|t-s| := by
    rw [←dist_eq_norm]
    have h1 := B.lip.dist_le_mul (B.flow z q) (B.flow z s)
    have h2 := mul_le_mul_of_nonneg_left (flow_time_dist B z q s) B.L.coe_nonneg
    have h3 := mul_le_mul_of_nonneg_left hq (mul_nonneg B.L.coe_nonneg hC)
    nlinarith
  have hF0 : F s=0 := by simp [F]
  rcases le_total s t with h|h
  · have hh := norm_image_sub_le_of_norm_deriv_le_segment' (f:=F)
        (f':=fun q=>B.F (B.flow z q)-B.F (B.flow z s))
        (a:=s) (b:=t)
        (fun q _=>(hF q).hasDerivWithinAt)
        (fun q hq=>hbound q (by rw [abs_of_nonneg (sub_nonneg.mpr hq.1),abs_of_nonneg (sub_nonneg.mpr h)]; linarith [hq.2]))
        t ⟨h,le_rfl⟩
    rw [hF0,sub_zero] at hh
    unfold F at hh
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh ⊢
    nlinarith
  · have hh := norm_image_sub_le_of_norm_deriv_le_segment' (f:=F)
        (f':=fun q=>B.F (B.flow z q)-B.F (B.flow z s))
        (a:=t) (b:=s)
        (fun q _=>(hF q).hasDerivWithinAt)
        (fun q hq=>hbound q (by rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hq.2)),abs_of_nonpos (sub_nonpos.mpr h)]; linarith [hq.1]))
        s ⟨h,le_rfl⟩
    rw [hF0,zero_sub,norm_neg] at hh
    unfold F at hh
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh ⊢
    nlinarith

theorem heightGap_lipschitz (z w : ℝ×ℝ) : |heightGap z-heightGap w|≤2*dist z w := by
  have h : heightGap z-heightGap w=(z.1-w.1)-(z.2-w.2) := by unfold heightGap; ring
  rw [h]
  have hh := abs_sub_le (z.1-w.1) 0 (z.2-w.2)
  simp only [sub_zero,zero_sub,abs_neg] at hh
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  linarith [le_max_left |z.1-w.1| |z.2-w.2|,le_max_right |z.1-w.1| |z.2-w.2|]

theorem derivative_height_lower (F : ℝ→ℝ) (s t m : ℝ) (hm : 0<m)
    (hd : ∀ q∈Icc (min s t) (max s t),HasDerivAt F (deriv F q) q)
    (hl : ∀ q∈Icc (min s t) (max s t),m≤deriv F q) :
    m*|t-s|≤|F t-F s| := by
  let G := fun q=>F q-m*q
  have hG (q : ℝ) (hq : q∈Icc (min s t) (max s t)) : HasDerivAt G (deriv F q-m) q := by
    have hh : HasDerivAt (fun q : ℝ=>m*q) m q := by simpa using (hasDerivAt_id q).const_mul m
    exact (hd q hq).sub hh
  have hc : ContinuousOn G (Icc (min s t) (max s t)) := fun q hq=>(hG q hq).continuousAt.continuousWithinAt
  have hmono : MonotoneOn G (Icc (min s t) (max s t)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc (fun q hq=>(hG q (interior_subset hq)).differentiableAt.differentiableWithinAt)
      (fun q hq=>by rw [(hG q (interior_subset hq)).deriv]; linarith [hl q (interior_subset hq)])
  have hs : s∈Icc (min s t) (max s t) := ⟨min_le_left _ _,le_max_left _ _⟩
  have ht : t∈Icc (min s t) (max s t) := ⟨min_le_right _ _,le_max_right _ _⟩
  rcases le_total s t with h|h
  · have hh := hmono hs ht h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    dsimp [G] at hh
    linarith [le_abs_self (F t-F s)]
  · have hh := hmono ht hs h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    dsimp [G] at hh
    linarith [neg_abs_le (F t-F s)]

#print axioms flow_time_taylor
#print axioms heightGap_lipschitz
#print axioms derivative_height_lower
end
end SevenHomoclinic
