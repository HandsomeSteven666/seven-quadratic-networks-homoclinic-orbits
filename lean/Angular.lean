import Recurrence
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

def angularCross (a b A : ℝ) (z : ℝ×ℝ) : ℝ :=
  z.1 * criticalScaledV a b A z.1 z.2 - z.2 * criticalScaledU a b A z.1 z.2

def linA (a b u v : ℝ) := (1-a)*u-Real.sqrt (b-1)*v
def linB (b u v : ℝ) := (1-b)*u-Real.sqrt (b-1)*v

def angularScaled (a b : ℝ) (z : ℝ×ℝ) (p : ℝ×ℝ) : ℝ :=
  let r := p.1
  let A := p.2
  let u := z.1
  let v := z.2
  u*(u+r*(hqCoef a b*u^2+hrCoef a b*u*v+hsCoef a b*v^2)
    -(A-hopfValue a b)*((b-a)/(b-1)+r*linA a b u v)*linB b u v)
    -v*(-v+r*hpCoef b*u*v)

theorem angular_scaled_cont (a b : ℝ) :
    Continuous (fun p : (ℝ×ℝ)×(ℝ×ℝ)=>angularScaled a b p.1 p.2) := by
  unfold angularScaled linA linB
  fun_prop

theorem angular_scale (a b A r : ℝ) (z : ℝ×ℝ) (ha : 1<a) (hb : a<b) :
    angularCross a b A (r • z) = r^2*angularScaled a b z (r,A) := by
  have hR : 0<b-1 := sub_pos.mpr (ha.trans hb)
  have h1 : Sx b-a*Sy b=(b-a)/(b-1) := by
    unfold Sx Sy
    field_simp [ne_of_gt hR]
  have h2 : Sx b-b*Sy b=0 := by
    unfold Sx Sy
    field_simp [ne_of_gt hR]
  have hU : criticalScaledU a b A (r*z.1) (r*z.2) =
      hopfFieldU (hpCoef b) (r*z.1) (r*z.2) :=
    (critical_chart_matches a b _ _ ha hb).1
  have hV : criticalScaledV a b A (r*z.1) (r*z.2) =
      hopfFieldV (hqCoef a b) (hrCoef a b) (hsCoef a b) (r*z.1) (r*z.2) -
          (A-hopfValue a b)*((b-a)/(b-1)+r*linA a b z.1 z.2)*(r*linB b z.1 z.2) := by
    have hc := (critical_chart_matches a b (r*z.1) (r*z.2) ha hb).2
    rw [←hc]
    unfold criticalScaledV f criticalChartX criticalChartY linA linB
    have hf1 : Sx b+r*z.1-Real.sqrt (b-1)*(r*z.2)-a*(Sy b+r*z.1) =
        (b-a)/(b-1)+r*((1-a)*z.1-Real.sqrt (b-1)*z.2) := by nlinarith [h1]
    have hf2 : Sx b+r*z.1-Real.sqrt (b-1)*(r*z.2)-b*(Sy b+r*z.1) =
        r*((1-b)*z.1-Real.sqrt (b-1)*z.2) := by nlinarith [h2]
    rw [hf1,hf2]
    ring
  unfold angularCross angularScaled
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [hU,hV]
  unfold hopfFieldU hopfFieldV
  ring

theorem angular_pos_near_hopf (a b : ℝ) (ha : 1<a) (hb : a<b) :
    ∃ ε>0, ∀ A z, |A-hopfValue a b|<ε → ‖z‖<ε →
      (z.1^2+z.2^2)/2 ≤ angularCross a b A z := by
  let K := Metric.sphere (0:ℝ×ℝ) 1
  let O := {p : (ℝ×ℝ)×(ℝ×ℝ) | (p.1.1^2+p.1.2^2)/2<angularScaled a b p.1 p.2}
  have ho : IsOpen O := isOpen_lt (by fun_prop) (angular_scaled_cont a b)
  have hK : IsCompact K := isCompact_sphere _ _
  have hsub : K ×ˢ ({(0,hopfValue a b)} : Set (ℝ×ℝ)) ⊆ O := by
    intro z hz
    have hnorm : ‖z.1‖=1 := by
      have hh : z.1∈Metric.sphere (0:ℝ×ℝ) 1 := hz.1
      rwa [Metric.mem_sphere,dist_zero_right] at hh
    have hn : z.1≠0 := by intro h; rw [h,norm_zero] at hnorm; norm_num at hnorm
    have h2 : z.2=(0,hopfValue a b) := hz.2
    change (z.1.1^2+z.1.2^2)/2<angularScaled a b z.1 z.2
    rw [h2]
    unfold angularScaled
    simp
    have hh : 0<z.1.1^2+z.1.2^2 := by
      by_contra! h
      have h1 : z.1.1=0 := by nlinarith [sq_nonneg z.1.1,sq_nonneg z.1.2]
      have h2 : z.1.2=0 := by nlinarith [sq_nonneg z.1.1,sq_nonneg z.1.2]
      exact hn (Prod.ext h1 h2)
    nlinarith
  obtain ⟨W,V,hWo,hVo,hKW,hV,hWV⟩ := generalized_tube_lemma hK isCompact_singleton ho hsub
  have hvn : V∈𝓝 ((0,hopfValue a b):ℝ×ℝ) := hVo.mem_nhds (hV (by simp))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hvn
  refine ⟨ε,hε,?_⟩
  intro A z hA hz
  by_cases hn : z=0
  · rw [hn]; simp [angularCross]
  · let r := ‖z‖
    have hr : 0<r := norm_pos_iff.mpr hn
    let p := r⁻¹ • z
    have hp1 : ‖p‖=1 := by
      unfold p
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
      exact inv_mul_cancel₀ (ne_of_gt hr)
    have hpK : p∈K := by
      unfold K
      rw [Metric.mem_sphere,dist_zero_right,hp1]
    have hparam : (r,A)∈V := by
      apply hball
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hr,max_lt_iff]
      exact ⟨hz,hA⟩
    have hpos : (p.1^2+p.2^2)/2<angularScaled a b p (r,A) :=
      hWV (show (p,(r,A))∈W ×ˢ V from ⟨hKW hpK,hparam⟩)
    have hre : r • p=z := by unfold p; rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hr),one_smul]
    rw [←hre,angular_scale a b A r p ha hb]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    have hh := mul_le_mul_of_nonneg_left (le_of_lt hpos) (sq_nonneg r)
    nlinarith

#print axioms angular_scale
#print axioms angular_pos_near_hopf
end
end SevenHomoclinic
