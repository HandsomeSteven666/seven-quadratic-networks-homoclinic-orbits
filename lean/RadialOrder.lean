import Polar
import Transverse
import Mathlib.Topology.Order.MonotoneContinuity
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

theorem polar_radius_cont (p : PolarCurve) : Continuous p.radius :=
  continuous_iff_continuousAt.mpr (fun t=>(polar_radius_deriv p t).continuousAt)

theorem polar_unit_sq (p : PolarCurve) (t : ℝ) : p.xunit t^2+p.yunit t^2=1 := by
  unfold PolarCurve.xunit PolarCurve.yunit
  have hr := ne_of_gt (polar_radius_pos p t)
  field_simp [hr]
  linarith [polar_radius_sq p t]

theorem polar_reconstruct (p : PolarCurve) (t : ℝ) :
    p.radius t*p.xunit t=p.U t ∧ p.radius t*p.yunit t=p.V t := by
  unfold PolarCurve.xunit PolarCurve.yunit
  have hr := ne_of_gt (polar_radius_pos p t)
  constructor <;> field_simp [hr]

theorem polar_equal_after_rotation (p : PolarCurve) (s t : ℝ)
    (hθ : p.theta t=p.theta s+2*Real.pi) (hr : p.radius t=p.radius s) :
    (p.U t,p.V t)=(p.U s,p.V s) := by
  obtain ⟨hx1,hy1⟩ := polar_unit_identity p s
  obtain ⟨hx2,hy2⟩ := polar_unit_identity p t
  rw [hθ,Real.cos_add_two_pi,Real.sin_add_two_pi] at hx2 hy2
  have hx : p.xunit t=p.xunit s := hx2.trans hx1.symm
  have hy : p.yunit t=p.yunit s := hy2.trans hy1.symm
  obtain ⟨hu1,hv1⟩ := polar_reconstruct p s
  obtain ⟨hu2,hv2⟩ := polar_reconstruct p t
  rw [hr,hx] at hu2
  rw [hr,hy] at hv2
  exact Prod.ext (hu2.symm.trans hu1) (hv2.symm.trans hv1)

theorem polar_cross_dot (p : PolarCurve) (t : ℝ) :
    p.U 0*p.V t-p.V 0*p.U t = p.radius 0*p.radius t*Real.sin (p.theta t) ∧
    p.U 0*p.U t+p.V 0*p.V t = p.radius 0*p.radius t*Real.cos (p.theta t) := by
  obtain ⟨hx,hy⟩ := polar_unit_identity p t
  obtain ⟨hu0,hv0⟩ := polar_reconstruct p 0
  obtain ⟨hu,hv⟩ := polar_reconstruct p t
  have hh := polar_unit_sq p 0
  constructor <;> rw [←hu0,←hv0,←hu,←hv,hx,hy]
  · calc
      _ = p.radius 0*p.radius t*Real.sin (p.theta t)*(p.xunit 0^2+p.yunit 0^2) := by ring
      _ = _ := by rw [hh,mul_one]
  · calc
      _ = p.radius 0*p.radius t*Real.cos (p.theta t)*(p.xunit 0^2+p.yunit 0^2) := by ring
      _ = _ := by rw [hh,mul_one]

theorem polar_ray_angle (p : PolarCurve) (t : ℝ)
    (hcross : p.U 0*p.V t-p.V 0*p.U t=0)
    (hdot : 0<p.U 0*p.U t+p.V 0*p.V t) :
    ∃ n : ℤ, p.theta t=(n:ℝ)*(2*Real.pi) := by
  obtain ⟨hc,hd⟩ := polar_cross_dot p t
  rw [hcross] at hc
  rw [hd] at hdot
  have hr := mul_pos (polar_radius_pos p 0) (polar_radius_pos p t)
  have hsin : Real.sin (p.theta t)=0 := (mul_eq_zero.mp hc.symm).resolve_left (ne_of_gt hr)
  have hcos : 0<Real.cos (p.theta t) := (mul_pos_iff.mp hdot).resolve_right (by intro h; linarith [h.1]) |>.2
  have he : Real.cos (p.theta t)=1 := by
    rcases Real.sin_eq_zero_iff_cos_eq.mp hsin with h|h
    · exact h
    · linarith
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff (p.theta t)).mp he
  exact ⟨n,hn.symm⟩

theorem continuous_nonzero_sign (F : ℝ→ℝ) (hc : Continuous F) (hne : ∀ t,F t≠0) :
    (∀ t,0<F t) ∨ (∀ t,F t<0) := by
  rcases lt_or_gt_of_ne (hne 0) with h0|h0
  · right
    intro t
    by_contra! ht
    have hp : 0<F t := lt_of_le_of_ne ht (Ne.symm (hne t))
    rcases le_total 0 t with h|h
    · obtain ⟨s,hs,he⟩ := intermediate_value_Icc h hc.continuousOn ⟨le_of_lt h0,le_of_lt hp⟩
      exact hne s he
    · obtain ⟨s,hs,he⟩ := intermediate_value_Icc' h hc.continuousOn ⟨le_of_lt h0,le_of_lt hp⟩
      exact hne s he
  · left
    intro t
    by_contra! ht
    have hn : F t<0 := lt_of_le_of_ne ht (hne t)
    rcases le_total 0 t with h|h
    · obtain ⟨s,hs,he⟩ := intermediate_value_Icc' h hc.continuousOn ⟨le_of_lt hn,le_of_lt h0⟩
      exact hne s he
    · obtain ⟨s,hs,he⟩ := intermediate_value_Icc h hc.continuousOn ⟨le_of_lt hn,le_of_lt h0⟩
      exact hne s he

theorem radial_sequence_gap (ρ : ℝ→ℝ) (hρ : Continuous ρ) (P : ℝ) (hP : 0<P)
    (hn : ∀ s,ρ (s+P)≠ρ s) :
    ∃ ε>0, ∀ n : ℕ, 0<n → ε≤|ρ ((n:ℝ)*P)-ρ 0| := by
  let F := fun s=>ρ (s+P)-ρ s
  have hF : Continuous F := (hρ.comp (continuous_id.add continuous_const)).sub hρ
  have hne : ∀ s,F s≠0 := fun s=>sub_ne_zero.mpr (hn s)
  rcases continuous_nonzero_sign F hF hne with hp|hm
  · refine ⟨F 0,hp 0,?_⟩
    intro n hn
    have hstep : ∀ n : ℕ, ρ ((n:ℝ)*P)<ρ (((n+1:ℕ):ℝ)*P) := by
      intro n
      have h := hp ((n:ℝ)*P)
      dsimp [F] at h
      push_cast
      rw [add_mul,one_mul]
      linarith
    have hmono : Monotone (fun n : ℕ=>ρ ((n:ℝ)*P)) := monotone_nat_of_le_succ (fun n=>le_of_lt (hstep n))
    have hh := hmono (show 1≤n by omega)
    simp only [Nat.cast_one,one_mul] at hh
    dsimp [F]
    rw [zero_add]
    linarith [le_abs_self (ρ ((n:ℝ)*P)-ρ 0)]
  · refine ⟨-F 0,neg_pos.mpr (hm 0),?_⟩
    intro n hn
    have hstep : ∀ n : ℕ, ρ (((n+1:ℕ):ℝ)*P)<ρ ((n:ℝ)*P) := by
      intro n
      have h := hm ((n:ℝ)*P)
      dsimp [F] at h
      push_cast
      rw [add_mul,one_mul]
      linarith
    have hmono : Antitone (fun n : ℕ=>ρ ((n:ℝ)*P)) := antitone_nat_of_succ_le (fun n=>le_of_lt (hstep n))
    have hh := hmono (show 1≤n by omega)
    simp only [Nat.cast_one,one_mul] at hh
    dsimp [F]
    rw [zero_add]
    linarith [neg_abs_le (ρ ((n:ℝ)*P)-ρ 0)]

#print axioms polar_equal_after_rotation
#print axioms polar_ray_angle
#print axioms radial_sequence_gap
end
end SevenHomoclinic
