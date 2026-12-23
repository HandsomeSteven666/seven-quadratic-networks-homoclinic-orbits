import Orbit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem second_deriv_nonpos_at_global_max (u v : ℝ → ℝ) (t d : ℝ)
    (hu : ∀ z, HasDerivAt u (v z) z) (hmax : ∀ z, u z ≤ u t)
    (hd : HasDerivAt v d t) : d ≤ 0 := by
  have hl : IsLocalMax u t := (isMaxOn_univ_iff.mpr hmax).isLocalMax (by simp)
  have hz : v t = 0 := (hu t).deriv.symm.trans hl.deriv_eq_zero
  by_contra! hp
  have hpos : {z | 0 < slope v t z} ∈ 𝓝[{t}ᶜ] t :=
    (hasDerivAt_iff_tendsto_slope.mp hd).eventually (Ioi_mem_nhds hp)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp hpos
  let b := t+ε/2
  have hb : t < b := by dsimp [b]; linarith
  have hc : Continuous u := continuous_iff_continuousAt.mpr (fun z => (hu z).continuousAt)
  obtain ⟨z,hzI,hez⟩ := exists_deriv_eq_slope u hb hc.continuousOn
    (fun z _ => (hu z).differentiableAt.differentiableWithinAt)
  have hzI' : z ∈ Metric.ball t ε ∩ ({t} : Set ℝ)ᶜ := by
    constructor
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hzI.1)]
      dsimp [b] at hzI
      linarith [hzI.2]
    · simpa using ne_of_gt hzI.1
  have hvs : 0 < v z := by
    have hx : 0 < slope v t z := he hzI'
    rw [slope_def_field,hz,sub_zero] at hx
    exact (div_pos_iff.mp hx).resolve_right (by intro h; linarith [h.2, hzI.1]) |>.1
  rw [(hu z).deriv] at hez
  have hu' : 0 < (u b-u t)/(b-t) := hez ▸ hvs
  have hz' : 0 < u b-u t := (div_pos_iff.mp hu').resolve_right
    (by intro h; linarith [h.2,hb]) |>.1
  linarith [hmax b]

theorem periodic_max_exists (u : ℝ → ℝ) (T : ℝ) (hT : 0<T)
    (hp : Function.Periodic u T) (hc : Continuous u) : ∃ t, ∀ z, u z ≤ u t := by
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) T).Nonempty from ⟨0,by simp [le_of_lt hT]⟩) hc.continuousOn
  refine ⟨t,?_⟩
  intro z
  obtain ⟨z',hz',he⟩ := hp.exists_mem_Ico hT z 0
  rw [zero_add] at hz'
  rw [he]
  exact hmax ⟨hz'.1,le_of_lt hz'.2⟩

structure PositivePeriodic (a b A : ℝ) where
  X : ℝ → ℝ
  Y : ℝ → ℝ
  T : ℝ
  posT : 0<T
  periodicX : Function.Periodic X T
  periodicY : Function.Periodic Y T
  positiveX : ∀ t, 0<X t
  positiveY : ∀ t, 0<Y t
  dX : ∀ t, HasDerivAt X (f a b A (X t) (Y t)) t
  dY : ∀ t, HasDerivAt Y (g (X t) (Y t)) t

theorem max_Y_interval (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (t : ℝ) (hM : ∀ z, p.Y z ≤ p.Y t) :
    1/(b-1) ≤ p.Y t ∧ p.Y t ≤ 1/(a-1) := by
  classical
  have hb' : 1<b := lt_trans ha hb
  have hl : IsLocalMax p.Y t := (isMaxOn_univ_iff.mpr hM).isLocalMax (by simp)
  have hy0 : g (p.X t) (p.Y t) = 0 := (p.dY t).deriv.symm.trans hl.deriv_eq_zero
  have hxy : p.X t = p.Y t+1 := by
    unfold g at hy0
    have h := (mul_eq_zero.mp hy0).resolve_left (ne_of_gt (p.positiveY t))
    linarith
  have hdd := (p.dY t).mul (((p.dX t).sub (p.dY t)).sub_const 1)
  have hY2 : HasDerivAt (fun z => g (p.X z) (p.Y z))
      (p.Y t * f a b A (p.X t) (p.Y t)) t := by
    unfold g
    convert hdd using 1
    rw [hy0]
    ring
  have h := second_deriv_nonpos_at_global_max _ _ t _ p.dY hM hY2
  have hff : f a b A (p.X t) (p.Y t) ≤ 0 := nonpos_of_mul_nonpos_right h (p.positiveY t)
  have hfac : (1-(a-1)*p.Y t)*(1-(b-1)*p.Y t) ≤ 0 := by
    unfold f at hff
    rw [hxy] at hff
    have he : A*(p.Y t+1-a*p.Y t)*(p.Y t+1-b*p.Y t) =
        A*((1-(a-1)*p.Y t)*(1-(b-1)*p.Y t)) := by ring
    rw [he] at hff
    exact nonpos_of_mul_nonpos_right hff hA
  have hd : 0 < (b-a)*p.Y t := mul_pos (sub_pos.mpr hb) (p.positiveY t)
  have horder : 1-(b-1)*p.Y t < 1-(a-1)*p.Y t := by nlinarith
  constructor
  · apply (div_le_iff₀ (sub_pos.mpr hb')).mpr
    by_contra! hneg
    have h1 : 0 < 1-(b-1)*p.Y t := by nlinarith
    have h2 : 0 < 1-(a-1)*p.Y t := lt_trans h1 horder
    exact (not_lt_of_ge hfac) (mul_pos h2 h1)
  · apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
    by_contra! hneg
    have h1 : 1-(a-1)*p.Y t < 0 := by nlinarith
    have h2 : 1-(b-1)*p.Y t < 0 := lt_trans horder h1
    exact (not_lt_of_ge hfac) (mul_pos_of_neg_of_neg h1 h2)

/-- Actual periodic ODE trajectories satisfy the manuscript's parameter-independent
rectangle bound, in a non-strict form not needing uniqueness of ODE solutions. -/
theorem periodic_rectangle (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) : ∀ t, p.X t ≤ b/(a-1) ∧ p.Y t ≤ 1/(a-1) := by
  have hyc : Continuous p.Y := continuous_iff_continuousAt.mpr (fun t => (p.dY t).continuousAt)
  have hxc : Continuous p.X := continuous_iff_continuousAt.mpr (fun t => (p.dX t).continuousAt)
  obtain ⟨ty,hMy⟩ := periodic_max_exists p.Y p.T p.posT p.periodicY hyc
  have hY := (max_Y_interval a b A ha hb hA p ty hMy).2
  obtain ⟨tx,hMx⟩ := periodic_max_exists p.X p.T p.posT p.periodicX hxc
  have hl : IsLocalMax p.X tx := (isMaxOn_univ_iff.mpr hMx).isLocalMax (by simp)
  have hx0 : f a b A (p.X tx) (p.Y tx) = 0 := (p.dX tx).deriv.symm.trans hl.deriv_eq_zero
  unfold f at hx0
  have hbpos : 0<b := by linarith
  have hbY : b*p.Y tx ≤ b/(a-1) := by
    apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
    have ht := (le_div_iff₀ (sub_pos.mpr ha)).mp ((hMy tx).trans hY)
    nlinarith [mul_nonneg (le_of_lt hbpos) (sub_nonneg.mpr ht)]
  have hx : p.X tx ≤ b/(a-1) := by
    rcases mul_eq_zero.mp hx0 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact False.elim ((ne_of_gt hA) h)
      · have hh : a*p.Y tx ≤ b*p.Y tx :=
          mul_le_mul_of_nonneg_right (le_of_lt hb) (le_of_lt (p.positiveY tx))
        linarith
    · linarith
  intro t
  exact ⟨(hMx t).trans hx,(hMy t).trans hY⟩

#print axioms periodic_rectangle
end
end SevenHomoclinic

