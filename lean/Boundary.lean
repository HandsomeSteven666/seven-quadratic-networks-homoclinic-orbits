import Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem y_exp_bound (a b A : ℝ) (p : PositivePeriodic a b A) (M : ℝ)
    (hM : ∀ t, p.X t ≤ M) (s t : ℝ) (hst : s≤t) :
    p.Y t ≤ p.Y s * Real.exp (M*(t-s)) := by
  let u := fun z : ℝ => Real.exp (-M*z)*p.Y z
  have hd (z : ℝ) : HasDerivAt u
    ((Real.exp (-M*z))*(g (p.X z) (p.Y z)-M*p.Y z)) z := by
    have h1 := ((hasDerivAt_id z).const_mul (-M)).exp
    have h := h1.mul (p.dY z)
    convert h using 1
    simp only [id_eq]
    ring
  have hanti : Antitone u := antitone_of_deriv_nonpos
    (fun z => (hd z).differentiableAt) (fun z => by
      rw [(hd z).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
      unfold g
      have h1 : p.X z - p.Y z - 1 - M ≤ 0 := by linarith [hM z,p.positiveY z]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt (p.positiveY z)) h1])
  have h := hanti hst
  change Real.exp (-M*t)*p.Y t ≤ Real.exp (-M*s)*p.Y s at h
  have hh := mul_le_mul_of_nonneg_left h (le_of_lt (Real.exp_pos (M*t)))
  have h1 : Real.exp (M*t) * (Real.exp (-M*t)*p.Y t)=p.Y t := by
    rw [← mul_assoc,← Real.exp_add]
    simp
  have h2 : Real.exp (M*t)*(Real.exp (-M*s)*p.Y s)=p.Y s*Real.exp (M*(t-s)) := by
    rw [← mul_assoc,← Real.exp_add,show M*t + -M*s=M*(t-s) by ring]
    ring
  rwa [h1,h2] at hh

theorem periodic_min_exists (u : ℝ → ℝ) (T : ℝ) (hT : 0<T)
    (hp : Function.Periodic u T) (hc : Continuous u) : ∃ t, ∀ z, u t ≤ u z := by
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) T).Nonempty from ⟨0,by simp [le_of_lt hT]⟩) hc.continuousOn
  refine ⟨t,?_⟩
  intro z
  obtain ⟨z',hz',he⟩ := hp.exists_mem_Ico hT z 0
  rw [zero_add] at hz'
  rw [he]
  exact hmin ⟨hz'.1,le_of_lt hz'.2⟩

theorem derivative_lower_bound_on_interval (u v : ℝ → ℝ) (s t B : ℝ) (hst : s≤t)
    (hd : ∀ z, HasDerivAt u (v z) z)
    (hv : ∀ z ∈ Icc s t, B≤v z) : u s+B*(t-s) ≤ u t := by
  rcases eq_or_lt_of_le hst with h|h
  · simp [h]
  · have hc : Continuous u := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope u h hc.continuousOn
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    rw [(hd z).deriv] at he
    have h1 := hv z (Ioo_subset_Icc_self hz)
    rw [he] at h1
    have h2 := (le_div_iff₀ (sub_pos.mpr h)).mp h1
    linarith

/-- Uniform separation from both boundary axes, by explicit differential
inequalities, independent of any parameter-continuous-dependence theorem. -/
theorem uniform_boundary_separation (a b A0 A1 : ℝ)
    (ha : 1<a) (hb : a<b) (h0 : 0<A0) (h01 : A0≤A1) :
    ∃ ε > 0, ∀ A, A0≤A → A≤A1 → ∀ p : PositivePeriodic a b A, ∀ t, ε≤p.Y t ∧ ε≤p.X t := by
  have hA1 : 0<A1 := h0.trans_le h01
  have hap : 0<a := by linarith
  have hbp : 0<b := hap.trans hb
  let M := b/(a-1)
  have hM : 0<M := div_pos hbp (sub_pos.mpr ha)
  let T := 16*(M+1)/A0
  have hT : 0<T := by dsimp [T]; positivity
  let K := A1*(a+b)*M
  have hK : 0<K := by dsimp [K]; positivity
  let e := min (1/(4*b)) (1/(2*K*T))
  have he : 0<e := lt_min (by positivity) (by positivity)
  let ε := e*Real.exp (-M*T)
  have hε : 0<ε := mul_pos he (Real.exp_pos _)
  refine ⟨ε,hε,?_⟩
  intro A h0A hA1A p t
  have hAp : 0<A := h0.trans_le h0A
  have hrect := periodic_rectangle a b A ha hb hAp p
  have hX : ∀ t, p.X t≤M := fun t => (hrect t).1
  have hYc : Continuous p.Y := continuous_iff_continuousAt.mpr (fun z => (p.dY z).continuousAt)
  have hXc : Continuous p.X := continuous_iff_continuousAt.mpr (fun z => (p.dX z).continuousAt)
  obtain ⟨s,hs⟩ := periodic_min_exists p.Y p.T p.posT p.periodicY hYc
  have hmin : IsLocalMin p.Y s := (isMinOn_univ_iff.mpr hs).isLocalMin (by simp)
  have hgs : g (p.X s) (p.Y s)=0 := (p.dY s).deriv.symm.trans hmin.deriv_eq_zero
  have hxs : p.X s=p.Y s+1 := by
    unfold g at hgs
    have h := (mul_eq_zero.mp hgs).resolve_left (ne_of_gt (p.positiveY s))
    linarith
  have hys : ε < p.Y s := by
    classical
    by_contra! hsmall
    have hyt : ∀ z ∈ Icc s (s+T), p.Y z ≤ e := by
      intro z hz
      have hh := y_exp_bound a b A p M hX s z hz.1
      have hh' : Real.exp (M*(z-s))≤Real.exp (M*T) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hM)
        linarith [hz.2]
      calc p.Y z ≤ p.Y s*Real.exp (M*(z-s)) := hh
           _ ≤ ε*Real.exp (M*T) :=
              mul_le_mul hsmall hh' (le_of_lt (Real.exp_pos _)) (le_of_lt hε)
           _ = e := by
              dsimp [ε]
              rw [mul_assoc,← Real.exp_add]
              simp
    have hlow : ∀ z ∈ Icc s (s+T), -K*e ≤ f a b A (p.X z) (p.Y z) := by
      intro z hz
      have h₁ : A*(a+b)≤A1*(a+b) := mul_le_mul_of_nonneg_right hA1A (by positivity)
      have h₂ : A*(a+b)*p.X z≤A1*(a+b)*M :=
        mul_le_mul h₁ (hX z) (le_of_lt (p.positiveX z)) (by positivity)
      have h₃ : A*(a+b)*p.X z*p.Y z≤K*e :=
        mul_le_mul h₂ (hyt z hz) (le_of_lt (p.positiveY z)) (by dsimp [K]; positivity)
      unfold f
      nlinarith [mul_nonneg (le_of_lt hAp) (sq_nonneg (p.X z)),
        mul_nonneg (by positivity : 0≤A*a*b) (sq_nonneg (p.Y z))]
    have heT : K*e*T ≤ 1/2 := by
      have hh : e≤1/(2*K*T) := min_le_right _ _
      have hh' := (le_div_iff₀ (show 0<2*K*T by positivity)).mp hh
      nlinarith
    have hxlarge : ∀ z ∈ Icc s (s+T), 1/2≤p.X z := by
      intro z hz
      have hh := derivative_lower_bound_on_interval p.X (fun t=>f a b A (p.X t) (p.Y t))
        s z (-K*e) hz.1 p.dX (fun x hx => hlow x ⟨hx.1,hx.2.trans hz.2⟩)
      have hh' : K*e*(z-s)≤K*e*T := mul_le_mul_of_nonneg_left (by linarith [hz.2]) (by positivity)
      linarith [p.positiveY s]
    have hfast : ∀ z ∈ Icc s (s+T), A0/16≤f a b A (p.X z) (p.Y z) := by
      intro z hz
      have hsmallY : p.Y z≤1/(4*b) := (hyt z hz).trans (min_le_left _ _)
      have hbY : b*p.Y z ≤ 1/4 := by
        have hh := (le_div_iff₀ (show 0<4*b by positivity)).mp hsmallY
        nlinarith
      have haY : a*p.Y z≤b*p.Y z :=
        mul_le_mul_of_nonneg_right (le_of_lt hb) (le_of_lt (p.positiveY z))
      have h₁ : 1/4≤p.X z-a*p.Y z := by linarith [hxlarge z hz]
      have h₂ : 1/4≤p.X z-b*p.Y z := by linarith [hxlarge z hz]
      have h₃ : A0*(1/4)≤A*(p.X z-a*p.Y z) :=
        mul_le_mul h0A h₁ (by norm_num) (le_of_lt hAp)
      have h₄ : A0*(1/4)*(1/4)≤A*(p.X z-a*p.Y z)*(p.X z-b*p.Y z) :=
        mul_le_mul h₃ h₂ (by norm_num) (by positivity : 0≤A*(p.X z-a*p.Y z))
      unfold f
      linarith
    have hterminal := derivative_lower_bound_on_interval p.X
      (fun z=>f a b A (p.X z) (p.Y z)) s (s+T) (A0/16) (by linarith)
      p.dX hfast
    have hT' : A0/16*T=M+1 := by
      dsimp [T]
      field_simp
      ring
    have hterminal' : p.X s+A0/16*T ≤ p.X (s+T) := by
      simpa using hterminal
    rw [hT'] at hterminal'
    linarith [hX (s+T), p.positiveY s]
  have hYlower : ∀ z, ε≤p.Y z := fun z => (le_of_lt hys).trans (hs z)
  constructor
  · exact hYlower t
  · obtain ⟨tx,hMx⟩ := periodic_min_exists p.X p.T p.posT p.periodicX hXc
    have hl : IsLocalMin p.X tx := (isMinOn_univ_iff.mpr hMx).isLocalMin (by simp)
    have hfx : f a b A (p.X tx) (p.Y tx)=0 := (p.dX tx).deriv.symm.trans hl.deriv_eq_zero
    unfold f at hfx
    have hrel : p.Y tx≤p.X tx := by
      rcases mul_eq_zero.mp hfx with hf | hf
      · rcases mul_eq_zero.mp hf with hf | hf
        · exact False.elim ((ne_of_gt hAp) hf)
        · nlinarith [mul_nonneg (by linarith : 0≤a-1) (le_of_lt (p.positiveY tx))]
      · nlinarith [mul_nonneg (by linarith : 0≤b-1) (le_of_lt (p.positiveY tx))]
    exact (hYlower tx).trans (hrel.trans (hMx t))

#print axioms y_exp_bound
#print axioms derivative_lower_bound_on_interval
#print axioms uniform_boundary_separation
end
end SevenHomoclinic

