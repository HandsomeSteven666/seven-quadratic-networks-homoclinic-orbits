import GraphSubstitution
open Set Filter MeasureTheory
namespace SevenHomoclinic
noncomputable section

theorem shifted_damping_deriv (ε θ L x : ℝ) (hx : ε*x<1) :
    DifferentiableAt ℝ (shiftedDamping ε θ L) x := by
  unfold shiftedDamping lienardDamping projGamma
  have h : 2*(1-ε*x)≠0 := by linarith
  fun_prop (disch:=assumption)

theorem shifted_damping_zero (ε θ L : ℝ) (he : 0<ε) (hL : -1<L) (hR : ε*L<1) (hne : L≠1) :
    shiftedDamping ε θ L L=0 := by
  rw [shifted_damping_identity ε θ L L he hL hR hne,sub_self,zero_mul]

theorem shifted_damping_one_negative (ε θ L : ℝ) (he : 0<ε) (ht : θ<1) :
    shiftedDamping ε θ L 1<0 := by
  have hg : projGamma ε 1=0 := by unfold projGamma; ring_nf
  unfold shiftedDamping lienardDamping
  rw [hg,mul_zero,sub_zero]
  exact mul_neg_of_pos_of_neg he (sub_neg.mpr ht)

theorem shifted_cycle_cont {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L : ℝ) :
    Continuous (fun t=>cycleSpeed B.p t*shiftedDamping (projEps a b) (projTheta a b A) L (cycleXi B.p t)) := by
  have hy : Continuous B.p.Y := continuous_iff_continuousAt.mpr (fun t=>(B.p.dY t).continuousAt)
  have hw : Continuous (cycleSpeed B.p) := by unfold cycleSpeed projSpeed; exact (continuous_const.mul hy).div_const _
  have hξ : Continuous (cycleXi B.p) := cycle_xi_cont a b A ha hb hA B.p B.nonconstant
  have hf : Continuous (fun t=>shiftedDamping (projEps a b) (projTheta a b A) L (cycleXi B.p t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht := proj_path_strip a b (B.p.X t) (B.p.Y t) ha hb (B.p.positiveX t) (B.p.positiveY t)
      (periodic_strict_saddle_strip a b A ha hb hA B.p B.nonconstant t)
    exact (shifted_damping_deriv (projEps a b) (projTheta a b A) L (cycleXi B.p t) ht.2).continuousAt.comp (f:=cycleXi B.p) hξ.continuousAt
  exact hw.mul hf

theorem primitive_gamma_integral_zero {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A) :
    (∫ t in (0:ℝ)..B.T,cycleSpeed B.p t*projGamma (projEps a b) (cycleXi B.p t))=0 := by
  have h (t : ℝ) :
      cycleSpeed B.p t*projGamma (projEps a b) (cycleXi B.p t)=f a b A (B.p.X t) (B.p.Y t)/B.p.X t := by
    have hv := proj_vector_actual a b A (B.p.X t) (B.p.Y t) ha hb hA (B.p.positiveX t) (B.p.positiveY t)
      (periodic_strict_saddle_strip a b A ha hb hA B.p B.nonconstant t)
    dsimp only at hv
    unfold cycleSpeed cycleXi
    have hv2 := hv.2
    rw [neg_div,mul_neg] at hv2
    exact (neg_inj.mp hv2).symm
  simp_rw [h]
  exact periodic_log_integral_zero B.p.X _ B.T (fun t=>congrArg Prod.fst (B.periodic t))
    B.p.positiveX B.p.dX (cycle_f_cont B.p)

theorem primitive_shifted_integral_same {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A) (L : ℝ) :
    (∫ t in (0:ℝ)..B.T,cycleSpeed B.p t*shiftedDamping (projEps a b) (projTheta a b A) L (cycleXi B.p t))=
      ∫ t in (0:ℝ)..B.T,cycleSpeed B.p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi B.p t) := by
  have hd := cycle_damping_cont a b A ha hb B.p
  have hx : Continuous B.p.X := continuous_iff_continuousAt.mpr (fun t=>(B.p.dX t).continuousAt)
  have hg : Continuous (fun t=>cycleSpeed B.p t*projGamma (projEps a b) (cycleXi B.p t)) := by
    have he (t : ℝ) :
        cycleSpeed B.p t*projGamma (projEps a b) (cycleXi B.p t)=f a b A (B.p.X t) (B.p.Y t)/B.p.X t := by
      have hv := proj_vector_actual a b A (B.p.X t) (B.p.Y t) ha hb hA (B.p.positiveX t) (B.p.positiveY t)
        (periodic_strict_saddle_strip a b A ha hb hA B.p B.nonconstant t)
      dsimp only at hv
      unfold cycleSpeed cycleXi
      have hh := hv.2
      rw [neg_div,mul_neg] at hh
      exact (neg_inj.mp hh).symm
    simp_rw [he]
    exact (cycle_f_cont B.p).div hx (fun t=>ne_of_gt (B.p.positiveX t))
  have hg' : Continuous (fun t=>lienardRatio (projEps a b) (projTheta a b A) L*
      (cycleSpeed B.p t*projGamma (projEps a b) (cycleXi B.p t))) := continuous_const.mul hg
  have he (t : ℝ) : cycleSpeed B.p t*shiftedDamping (projEps a b) (projTheta a b A) L (cycleXi B.p t)=
      cycleSpeed B.p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi B.p t)-
      lienardRatio (projEps a b) (projTheta a b A) L*(cycleSpeed B.p t*projGamma (projEps a b) (cycleXi B.p t)) := by
    unfold shiftedDamping
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (hd.intervalIntegrable _ _) (hg'.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,primitive_gamma_integral_zero B ha hb hA,mul_zero,sub_zero]

theorem inner_shifted_positive_root {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b)
    (hAH : hopfValue a b<A)
    (hd : 0≤∫ t in (0:ℝ)..B.T,cycleSpeed B.p t*lienardDamping (projEps a b) (projTheta a b A) (cycleXi B.p t)) :
    let L := cycleXi B.p B.leftTurn
    let e := projEps a b
    let θ := projTheta a b A
    ∃ R∈Ioo 1 (cycleXi B.p B.rightTurn),lienardRatio e θ R=lienardRatio e θ L := by
  intro L e θ
  have hA : 0<A := (one_div_pos.mpr (sub_pos.mpr hb)).trans hAH
  obtain ⟨_,he,he1,_,_,_,_,_⟩ := proj_parameters a b ha hb
  obtain ⟨hθ,hθ1⟩ := proj_Theta_bounds a b A ha hb hAH
  have hstrip (t : ℝ) : -1<cycleXi B.p t ∧ e*cycleXi B.p t<1 :=
    proj_path_strip a b _ _ ha hb (B.p.positiveX t) (B.p.positiveY t)
      (periodic_strict_saddle_strip a b A ha hb hA B.p B.nonconstant t)
  have hL : -1<L := (hstrip B.leftTurn).1
  have hL1 := (cycle_xi_extrema B hL).1
  have hzero : shiftedDamping e θ L L=0 := shifted_damping_zero e θ L he hL (hstrip B.leftTurn).2 (ne_of_lt hL1)
  have h1neg := shifted_damping_one_negative e θ L he hθ1
  let F := fun t=>cycleSpeed B.p t*shiftedDamping e θ L (cycleXi B.p t)
  have hc := shifted_cycle_cont B ha hb hA L
  have hnonneg : 0≤∫ t in (0:ℝ)..B.T,F t := by unfold F; rw [primitive_shifted_integral_same B ha hb hA L]; exact hd
  have hpositive : ∃ t∈Icc 0 B.T,0<F t := by
    by_contra! h
    have hξ0 : cycleXi B.p 0=1 := by have hh:=B.gap0; rw [cycle_turn_gap] at hh; linarith
    have hF0 : F 0<0 := by
      unfold F
      rw [hξ0]
      exact mul_neg_of_pos_of_neg (cycle_projective_derivatives a b A ha hb hA B.p B.nonconstant 0).1 h1neg
    have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      B.posT hc.continuousOn continuous_const.continuousOn
      (fun t ht=>h t ⟨ht.1.le,ht.2⟩) ⟨0,⟨le_rfl,B.posT.le⟩,hF0⟩
    simp only [intervalIntegral.integral_zero] at hh
    linarith
  obtain ⟨t,ht,hFt⟩ := hpositive
  have hw := (cycle_projective_derivatives a b A ha hb hA B.p B.nonconstant t).1
  have hFpos : 0<shiftedDamping e θ L (cycleXi B.p t) :=
    (mul_pos_iff.mp hFt).resolve_right (by intro h; linarith [h.1]) |>.2
  have hx : 1<cycleXi B.p t := by
    by_contra! hh
    have hLx := (arch_xi_global_bounds B ha hb hA t).1
    rcases lt_or_eq_of_le hh with h|h
    · rcases lt_or_eq_of_le hLx with h'|h'
      · have hh := shifted_left_negative e θ L _ he he1 hθ hθ1 hL h' h
        linarith
      · rw [←h'] at hFpos
        linarith
    · rw [h] at hFpos
      linarith
  have hcont : ContinuousOn (shiftedDamping e θ L) (Icc 1 (cycleXi B.p t)) := by
    intro z hz
    have hz' : e*z<1 := (mul_le_mul_of_nonneg_left hz.2 he.le).trans_lt (hstrip t).2
    exact (shifted_damping_deriv e θ L z hz').continuousAt.continuousWithinAt
  obtain ⟨R,hR,hR0⟩ := intermediate_value_Icc hx.le hcont ⟨h1neg.le,hFpos.le⟩
  have hR1 : 1<R := lt_of_le_of_ne hR.1 (by intro he; rw [←he] at hR0; linarith)
  have hRt : R<cycleXi B.p t := lt_of_le_of_ne hR.2 (by intro he; rw [he] at hR0; linarith)
  have hRstrip : e*R<1 := (mul_le_mul_of_nonneg_left hR.2 he.le).trans_lt (hstrip t).2
  have hg := gamma_sign e R he (by linarith) hRstrip (ne_of_gt hR1)
  have hg0 : projGamma e R≠0 := by intro h; rw [h,zero_mul] at hg; linarith
  rw [shifted_damping_identity e θ L R he (by linarith) hRstrip (ne_of_gt hR1)] at hR0
  exact ⟨R,⟨hR1,hRt.trans_le (arch_xi_global_bounds B ha hb hA t).2⟩,
    sub_eq_zero.mp ((mul_eq_zero.mp hR0).resolve_right hg0)⟩

#print axioms primitive_shifted_integral_same
#print axioms inner_shifted_positive_root
end
end SevenHomoclinic
