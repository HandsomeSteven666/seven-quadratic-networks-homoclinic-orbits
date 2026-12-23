import Strict
open scoped Topology
namespace SevenHomoclinic
noncomputable section

def sourceEps (H D : ℝ) : ℝ := H*D/(H+D^2+1)
def sourceForm (H D u v : ℝ) : ℝ := H*u^2+v^2-sourceEps H D*u*v
def linearSourceDerivative (H D u v : ℝ) : ℝ :=
  (2*H*u-sourceEps H D*v)*v+(2*v-sourceEps H D*u)*(D*v-H*u)

theorem source_eps_bounds (H D : ℝ) (hH : 0<H) (hD : 0<D) :
    0<sourceEps H D ∧ sourceEps H D≤D ∧ sourceEps H D*D≤H := by
  have hd : 0<H+D^2+1 := by positivity
  unfold sourceEps
  refine ⟨by positivity,?_,?_⟩
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (le_of_lt hD) (sq_nonneg D)]
  · have hh : H*D*D≤H*(H+D^2+1) := by nlinarith [mul_self_nonneg H]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hd).mpr hh

theorem source_form_coercive (H D u v : ℝ) (hH : 0<H) (hD : 0<D) :
    (H*u^2+v^2)/2≤sourceForm H D u v := by
  obtain ⟨he,hed,heH⟩ := source_eps_bounds H D hH hD
  have he2 : (sourceEps H D)^2≤H := by
    exact (by nlinarith [mul_le_mul_of_nonneg_left hed (le_of_lt he),heH])
  have hh := mul_nonneg (sub_nonneg.mpr he2) (sq_nonneg u)
  unfold sourceForm
  nlinarith [sq_nonneg (v-sourceEps H D*u)]

theorem source_linear_growth (H D u v : ℝ) (hH : 0<H) (hD : 0<D) :
    (sourceEps H D*H*u^2+D*v^2)/2≤linearSourceDerivative H D u v := by
  obtain ⟨he,hed,heH⟩ := source_eps_bounds H D hH hD
  have heD2 : sourceEps H D*D^2≤H*D := by
    nlinarith [mul_le_mul_of_nonneg_right heH (le_of_lt hD)]
  have h1 : 0 ≤ sourceEps H D*(H*u-D*v)^2 :=
    mul_nonneg (le_of_lt he) (sq_nonneg _)
  have h2 : 0≤(H*D-sourceEps H D*D^2)*v^2 :=
    mul_nonneg (sub_nonneg.mpr heD2) (sq_nonneg _)
  have h3 : 0≤H*(D-sourceEps H D)*v^2 :=
    mul_nonneg (mul_nonneg (le_of_lt hH) (sub_nonneg.mpr hed)) (sq_nonneg _)
  have hsum : 0 ≤ H*(linearSourceDerivative H D u v-(sourceEps H D*H*u^2+D*v^2)/2) := by
    unfold linearSourceDerivative
    linarith only [show H*((2*H*u-sourceEps H D*v)*v+
        (2*v-sourceEps H D*u)*(D*v-H*u)-(sourceEps H D*H*u^2+D*v^2)/2) =
        sourceEps H D*(H*u-D*v)^2/2+
        (H*D-sourceEps H D*D^2)*v^2/2+H*(D-sourceEps H D)*v^2 by ring,h1,h2,h3]
  have hres := nonneg_of_mul_nonneg_right hsum hH
  linarith

/-- Exact translation into the focus chart of the original normalized flow. -/
theorem focus_chart (a b A u v : ℝ) (hb : 1<b) :
    g (Sx b+u+v) (Sy b+u) = Sy b*v+u*v ∧
    f a b A (Sx b+u+v) (Sy b+u)-g (Sx b+u+v) (Sy b+u) =
       Sy b*((A*(b-a)-1)*v-A*(b-a)*(b-1)*u) +
       A*(v+(1-a)*u)*(v+(1-b)*u)-u*v := by
  constructor <;> simp only [f,g,Sx,Sy] <;> field_simp [ne_of_gt (sub_pos.mpr hb)] <;> ring

#print axioms source_form_coercive
#print axioms source_linear_growth
#print axioms focus_chart
end
end SevenHomoclinic

