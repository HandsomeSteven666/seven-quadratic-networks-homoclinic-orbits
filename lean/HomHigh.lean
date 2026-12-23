import High
open scoped Topology
open Set Filter MeasureTheory intervalIntegral
namespace SevenHomoclinic
noncomputable section

theorem global_max_of_two_limits (u : ℝ → ℝ) (L t : ℝ)
    (hc : Continuous u) (htop : Tendsto u atTop (𝓝 L)) (hbot : Tendsto u atBot (𝓝 L))
    (ht : L<u t) : ∃ z, ∀ x, u x≤u z := by
  let c := (L+u t)/2
  have hLc : L<c := by dsimp [c]; linarith
  have hct : c<u t := by dsimp [c]; linarith
  obtain ⟨B,hB⟩ := eventually_atTop.mp (htop.eventually (Iio_mem_nhds hLc))
  obtain ⟨A,hA⟩ := eventually_atBot.mp (hbot.eventually (Iio_mem_nhds hLc))
  let lo := min A t
  let hi := max B t
  have htI : t ∈ Icc lo hi := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨z,hz,hM⟩ := isCompact_Icc.exists_isMaxOn ⟨t,htI⟩ hc.continuousOn
  refine ⟨z,?_⟩
  intro x
  by_cases hx : x∈Icc lo hi
  · exact hM hx
  · push_neg at hx
    have hxt : u x<c := by
      by_cases hxl : x<lo
      · exact hA x ((le_of_lt hxl).trans (min_le_left _ _))
      · have hxh : hi<x := by
          by_contra! hnot
          exact hx ⟨le_of_not_gt hxl,hnot⟩
        exact hB x ((le_max_left _ _).trans (le_of_lt hxh))
    exact (le_of_lt (hxt.trans hct)).trans (hM htI)

theorem global_min_of_two_limits (u : ℝ → ℝ) (L t : ℝ)
    (hc : Continuous u) (htop : Tendsto u atTop (𝓝 L)) (hbot : Tendsto u atBot (𝓝 L))
    (ht : u t<L) : ∃ z, ∀ x, u z≤u x := by
  obtain ⟨z,hz⟩ := global_max_of_two_limits (fun x=> -u x) (-L) t hc.neg htop.neg hbot.neg
    (neg_lt_neg ht)
  exact ⟨z,fun x=>neg_le_neg_iff.mp (hz x)⟩

theorem critical_Y_factors (a b A : ℝ) (X Y : ℝ→ℝ) (t : ℝ)
    (hY : 0<Y t) (dX : ∀ z, HasDerivAt X (f a b A (X z) (Y z)) z)
    (dY : ∀ z, HasDerivAt Y (g (X z) (Y z)) z)
    (hc : IsLocalMax Y t ∨ IsLocalMin Y t) :
    X t=Y t+1 ∧ HasDerivAt (fun z=>g (X z) (Y z)) (Y t*f a b A (X t) (Y t)) t := by
  have hd : deriv Y t=0 := hc.elim IsLocalMax.deriv_eq_zero IsLocalMin.deriv_eq_zero
  have hg0 := (dY t).deriv.symm.trans hd
  have hxy : X t=Y t+1 := by
    unfold g at hg0
    have h := (mul_eq_zero.mp hg0).resolve_left (ne_of_gt hY)
    linarith
  refine ⟨hxy,?_⟩
  have hh := (dY t).mul (((dX t).sub (dY t)).sub_const 1)
  unfold g
  convert hh using 1
  rw [hg0]; ring

theorem factor_sign_max (a b A : ℝ) (X Y : ℝ→ℝ) (t : ℝ)
    (hY : 0<Y t) (hA : 0<A)
    (dX : ∀ z, HasDerivAt X (f a b A (X z) (Y z)) z)
    (dY : ∀ z, HasDerivAt Y (g (X z) (Y z)) z)
    (hmax : ∀ z, Y z≤Y t) :
    (1-(a-1)*Y t)*(1-(b-1)*Y t)≤0 := by
  obtain ⟨hxy,hdd⟩ := critical_Y_factors a b A X Y t hY dX dY
    (Or.inl ((isMaxOn_univ_iff.mpr hmax).isLocalMax (by simp)))
  have h := second_deriv_nonpos_at_global_max Y (fun z=>g (X z) (Y z)) t _ dY hmax hdd
  have hf := nonpos_of_mul_nonpos_right h hY
  unfold f at hf
  rw [hxy] at hf
  rw [show A*(Y t+1-a*Y t)*(Y t+1-b*Y t)=
    A*((1-(a-1)*Y t)*(1-(b-1)*Y t)) by ring] at hf
  exact nonpos_of_mul_nonpos_right hf hA

theorem factor_sign_min (a b A : ℝ) (X Y : ℝ→ℝ) (t : ℝ)
    (hY : 0<Y t) (hA : 0<A)
    (dX : ∀ z, HasDerivAt X (f a b A (X z) (Y z)) z)
    (dY : ∀ z, HasDerivAt Y (g (X z) (Y z)) z)
    (hmin : ∀ z, Y t≤Y z) :
    0≤(1-(a-1)*Y t)*(1-(b-1)*Y t) := by
  obtain ⟨hxy,hdd⟩ := critical_Y_factors a b A X Y t hY dX dY
    (Or.inr ((isMinOn_univ_iff.mpr hmin).isLocalMin (by simp)))
  have h := second_deriv_nonpos_at_global_max (fun z=> -Y z)
    (fun z=> -g (X z) (Y z)) t _ (fun z=>(dY z).neg) (fun z=>neg_le_neg (hmin z)) hdd.neg
  have hf : 0≤f a b A (X t) (Y t) :=
    nonneg_of_mul_nonneg_right (by linarith) hY
  unfold f at hf
  rw [hxy] at hf
  rw [show A*(Y t+1-a*Y t)*(Y t+1-b*Y t)=
    A*((1-(a-1)*Y t)*(1-(b-1)*Y t)) by ring] at hf
  exact nonneg_of_mul_nonneg_right hf hA

theorem homoclinic_Y_bounds (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositiveHomoclinic (f a b A) g (Sx a) (Sy a)) :
    (∀ t, p.Y t≤Sy a) ∧ ∃ t, p.X t=p.Y t+1 ∧ p.Y t≤Sy b := by
  have hb1 : 1<b := lt_trans ha hb
  have hYc : Continuous p.Y := continuous_iff_continuousAt.mpr (fun z=>(p.dY z).continuousAt)
  have hupper : ∀ t, p.Y t≤Sy a := by
    intro t
    by_contra! h
    obtain ⟨z,hmax⟩ := global_max_of_two_limits p.Y (Sy a) t hYc p.Ytop p.Ybot h
    have hh : Sy a<p.Y z := h.trans_le (hmax t)
    have h1 := (div_lt_iff₀ (sub_pos.mpr ha)).mp (show 1/(a-1)<p.Y z from hh)
    have h2 : 1-(b-1)*p.Y z<0 := by
      nlinarith [mul_pos (sub_pos.mpr hb) (p.positiveY z)]
    have h3 : 1-(a-1)*p.Y z<0 := by nlinarith
    exact (not_lt_of_ge (factor_sign_max a b A p.X p.Y z (p.positiveY z) hA p.dX p.dY hmax))
      (mul_pos_of_neg_of_neg h3 h2)
  have hbelow : ∃ t, p.Y t<Sy a := by
    classical
    by_contra! hn
    have hc : p.Y=fun _=>Sy a := funext (fun z=> le_antisymm (hupper z) (hn z))
    have hx : ∀ z, p.X z=Sx a := by
      intro z
      have hd := (p.dY z).deriv
      have hd' : deriv p.Y z=0 := by rw [hc]; simp
      rw [hd',g] at hd
      have hh := (mul_eq_zero.mp hd.symm).resolve_left (ne_of_gt (p.positiveY z))
      have hh' := (saddle_coords a ha).2.2.1
      have hy := congrFun hc z
      linarith
    obtain ⟨z,hz⟩ := p.distinct
    exact hz.elim (fun h=>h (hx z)) (fun h=>h (congrFun hc z))
  obtain ⟨t,ht⟩ := hbelow
  obtain ⟨z,hmin⟩ := global_min_of_two_limits p.Y (Sy a) t hYc p.Ytop p.Ybot ht
  have hz : p.Y z<Sy a := (hmin t).trans_lt ht
  obtain ⟨hxy,_⟩ := critical_Y_factors a b A p.X p.Y z (p.positiveY z) p.dX p.dY
    (Or.inr ((isMinOn_univ_iff.mpr hmin).isLocalMin (by simp)))
  refine ⟨hupper,z,hxy,?_⟩
  by_contra! hh
  have h1 := (lt_div_iff₀ (sub_pos.mpr ha)).mp (show p.Y z<1/(a-1) from hz)
  have h2 := (div_lt_iff₀ (sub_pos.mpr hb1)).mp (show 1/(b-1)<p.Y z from hh)
  exact (not_lt_of_ge (factor_sign_min a b A p.X p.Y z (p.positiveY z) hA p.dX p.dY hmin))
    (mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith))

theorem node_threshold_gt_one (b : ℝ) (hb : 1<b) : 1<nodeThreshold b := by
  have hs : 0≤Real.sqrt b*Real.sqrt (b-1) := by positivity
  have h1 := Real.sq_sqrt (show 0≤b by linarith)
  have h2 := Real.sq_sqrt (show 0≤b-1 by linarith)
  unfold nodeThreshold
  nlinarith

theorem high_eigen_slope_gt_one (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hn : nodeThreshold b ≤ A*(b-a)) :
    ∃ m : ℝ, A*(b-a)*(m-b)=m*(m-1) ∧ 1<m := by
  let h := A*(b-a)
  let D := (h-1)^2-4*h*(b-1)
  have hD : 0≤D := node_discriminant_nonnegative b h (lt_trans ha hb) hn
  let m := (h+1+Real.sqrt D)/2
  have hm : h*(m-b)=m*(m-1) := by
    have hs := Real.sq_sqrt hD
    dsimp [m]
    dsimp [D] at hs
    nlinarith
  have hh : 1<h := (node_threshold_gt_one b (lt_trans ha hb)).trans_le hn
  exact ⟨m,hm,by dsimp [m]; linarith [Real.sqrt_nonneg D]⟩

theorem no_high_homoclinic (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hn : nodeThreshold b ≤ A*(b-a)) :
    ¬ Nonempty (PositiveHomoclinic (f a b A) g (Sx a) (Sy a)) := by
  rintro ⟨p⟩
  obtain ⟨m,hm,hm1⟩ := high_eigen_slope_gt_one a b A ha hb hA hn
  have hb1 : 1<b := lt_trans ha hb
  obtain ⟨_,t,hxt,hyt⟩ := homoclinic_Y_bounds a b A ha hb hA p
  let u := fun t => U b m (p.X t) (p.Y t)
  let v := fun t => V b (p.Y t)
  let k := fun t => coef a b A m (u t) (v t)
  have hXc : Continuous p.X := continuous_iff_continuousAt.mpr (fun z => (p.dX z).continuousAt)
  have hYc : Continuous p.Y := continuous_iff_continuousAt.mpr (fun z => (p.dY z).continuousAt)
  have huc : Continuous u := by unfold u U; fun_prop
  have hvc : Continuous v := by unfold v V; fun_prop
  have hkc : Continuous k := by unfold k coef; fun_prop
  have hdu (z : ℝ) : HasDerivAt u (k z*u z+A*(m-b)^2*(v z)^2) z := by
    have hd := ((p.dX z).sub ((p.dY z).const_mul m)).sub_const ((b-m)/(b-1))
    convert hd using 1
    exact (normal_projection_identity a b A m (p.X z) (p.Y z) hb1 hm).symm
  let I := fun t => ∫ z in (0:ℝ)..t, k z
  let w := fun t => Real.exp (-I t)*u t
  have hI (t : ℝ) : HasDerivAt I (k t) t :=
    integral_hasDerivAt_right (hkc.intervalIntegrable 0 t)
      hkc.stronglyMeasurable.stronglyMeasurableAtFilter hkc.continuousAt
  have hdw (t : ℝ) : HasDerivAt w
      (Real.exp (-I t)* (A*(m-b)^2*(v t)^2)) t := by
    have hh := ((hI t).neg.exp).mul (hdu t)
    convert hh using 1
    ring
  have hwmono : Monotone w := monotone_of_deriv_nonneg
    (fun z => (hdw z).differentiableAt) (fun z => by rw [(hdw z).deriv]; positivity)
  have hform (x y : ℝ) (hxy : x=y+1) : U b m x y=(1-m)*(y-1/(b-1)) := by
    unfold U
    rw [hxy]
    field_simp [ne_of_gt (sub_pos.mpr hb1)]
    ring
  have hut : 0≤u t := by
    unfold u
    rw [hform _ _ hxt]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hyt)
  have hwt : 0≤w t := by unfold w; positivity
  have huinf : Tendsto u atTop (𝓝 (U b m (Sx a) (Sy a))) := by
    unfold u U
    exact (p.Xtop.sub (p.Ytop.const_mul m)).sub_const ((b-m)/(b-1))
  have hs : U b m (Sx a) (Sy a) < 0 := by
    rw [hform _ _ (by linarith [(saddle_coords a ha).2.2.1])]
    apply mul_neg_of_neg_of_pos (by linarith)
    have hrel : 1/(b-1)<1/(a-1) :=
      one_div_lt_one_div_of_lt (sub_pos.mpr ha) (by linarith)
    exact sub_pos.mpr hrel
  obtain ⟨B,hB⟩ := eventually_atTop.mp (huinf.eventually (Iio_mem_nhds hs))
  let z := max B t
  have huz : u z<0 := hB z (le_max_left _ _)
  have hwz : w z<0 := mul_neg_of_pos_of_neg (Real.exp_pos _) huz
  exact (not_lt_of_ge (hwt.trans (hwmono (le_max_right _ _)))) hwz

#print axioms global_max_of_two_limits
#print axioms homoclinic_Y_bounds
#print axioms no_high_homoclinic
end
end SevenHomoclinic

