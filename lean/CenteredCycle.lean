import TwoTurns
open Set Filter
namespace SevenHomoclinic
noncomputable section

def cycleShift {a b A : ℝ} (p : PositivePeriodic a b A) (s : ℝ) : PositivePeriodic a b A :=
  ⟨fun t=>p.X (s+t),fun t=>p.Y (s+t),p.T,p.posT,
    fun t=>by dsimp; rw [show s+(t+p.T)=(s+t)+p.T by ring,p.periodicX (s+t)],
    fun t=>by dsimp; rw [show s+(t+p.T)=(s+t)+p.T by ring,p.periodicY (s+t)],
    fun t=>p.positiveX (s+t),fun t=>p.positiveY (s+t),
    fun t=>by
      have ht : HasDerivAt (fun r : ℝ=>s+r) 1 t := (hasDerivAt_id t).const_add s
      simpa [Function.comp_def] using (p.dX (s+t)).comp t ht,
    fun t=>by
      have ht : HasDerivAt (fun r : ℝ=>s+r) 1 t := (hasDerivAt_id t).const_add s
      simpa [Function.comp_def] using (p.dY (s+t)).comp t ht⟩

theorem cycle_shift_nonconstant {a b A : ℝ} (p : PositivePeriodic a b A)
    (hn : NonconstantPeriodic p) (s : ℝ) : NonconstantPeriodic (cycleShift p s) := by
  by_contra! h
  unfold NonconstantPeriodic at h
  push_neg at h
  obtain ⟨t,ht⟩ := hn
  have h1 := h (-s)
  have h2 := h (t-s)
  dsimp [cycleShift] at h1 h2
  rw [show s+(-s)=0 by ring,add_zero] at h1
  rw [show s+(t-s)=t by ring,add_zero] at h2
  exact ht.elim (fun he=>he (h2.1.trans h1.1.symm)) (fun he=>he (h2.2.trans h1.2.symm))

theorem proj_focusX (a b : ℝ) (ha : 1<a) (hb : a<b) :
    2*projQ a b/projC a b=Sx b := by
  have hs : a+b≠0 := by linarith
  have hA : a≠0 := by linarith
  have hb' : b-1≠0 := by linarith
  have hC := (proj_parameters a b ha hb).2.2.2.2.1
  apply (div_eq_iff (ne_of_gt hC)).mpr
  unfold projC projD projQ projEps Sx
  field_simp [hs,hA,hb']
  ring

theorem cycle_centered_at_min (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) :
    ∃ s, let q := cycleShift p s
      heightGap (cycleTurnVec q 0)=0 ∧
      (∀ t,(cycleTurnVec q 0).2≤(cycleTurnVec q t).2) ∧
      (cycleTurnVec q 0).2<0 := by
  have hx : Continuous p.X := continuous_iff_continuousAt.mpr (fun t=>(p.dX t).continuousAt)
  obtain ⟨s,hmax⟩ := periodic_max_exists p.X p.T p.posT p.periodicX hx
  let q := cycleShift p s
  have hq := cycle_shift_nonconstant p hn s
  refine ⟨s,?_⟩
  have hXmax : ∀ t,q.X t≤q.X 0 := by intro t; simpa [q,cycleShift] using hmax (s+t)
  have hd0 : f a b A (q.X 0) (q.Y 0)=0 :=
    (q.dX 0).deriv.symm.trans ((isMaxOn_univ_iff.mpr hXmax).isLocalMax (by simp)).deriv_eq_zero
  have hstrip := periodic_strict_saddle_strip a b A ha hb hA q hq 0
  have hxb : q.X 0=b*q.Y 0 := by
    unfold f at hd0
    rcases mul_eq_zero.mp hd0 with h|h
    · exact False.elim ((ne_of_gt (mul_pos hA (sub_pos.mpr hstrip))) h)
    · exact sub_eq_zero.mp h
  have hξ : cycleXi q 0=1 := by
    unfold cycleXi projXi projQ projEps
    have hs : a+b≠0 := by linarith
    have hb' : b≠0 := by linarith
    rw [hxb]
    field_simp [hs,hb',ne_of_gt (q.positiveY 0),ne_of_gt (sub_pos.mpr hb)]
    ring
  have heq (t : ℝ) : cycleLogY q t=Real.log (Sx b/q.X t) := by
    unfold cycleLogY projLogY
    rw [←proj_focusX a b ha hb,div_div]
  have hsx : 0<Sx b := (saddle_coords b (ha.trans hb)).1
  have hlogmin (t : ℝ) : cycleLogY q 0≤cycleLogY q t := by
    rw [heq,heq]
    apply Real.log_le_log (div_pos hsx (q.positiveX 0))
    exact div_le_div_of_nonneg_left (le_of_lt hsx) (q.positiveX t) (hXmax t)
  have hy : Continuous q.Y := continuous_iff_continuousAt.mpr (fun t=>(q.dY t).continuousAt)
  obtain ⟨ty,hYmax⟩ := periodic_max_exists q.Y q.T q.posT q.periodicY hy
  have hYstrict := (strict_max_Y_interval a b A ha hb hA q hq ty hYmax).1
  have hg0 : g (q.X ty) (q.Y ty)=0 :=
    (q.dY ty).deriv.symm.trans ((isMaxOn_univ_iff.mpr hYmax).isLocalMax (by simp)).deriv_eq_zero
  have hEq := (mul_eq_zero.mp hg0).resolve_left (ne_of_gt (q.positiveY ty))
  have hSX := (saddle_coords b (ha.trans hb)).2.2.1
  have hXgt : Sx b<q.X 0 := by linarith [hXmax ty]
  have hlogneg : cycleLogY q 0<0 := by
    rw [heq]
    exact Real.log_neg (div_pos hsx (q.positiveX 0)) ((div_lt_one (q.positiveX 0)).mpr hXgt)
  exact ⟨by rw [cycle_turn_gap,hξ,sub_self],hlogmin,hlogneg⟩

#print axioms cycle_shift_nonconstant
#print axioms cycle_centered_at_min
end
end SevenHomoclinic
