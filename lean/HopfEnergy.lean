import Endpoint
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def H2 (u v : ℝ) := u^2+v^2
def c1 (p q s : ℝ) := (2*(p+q)+4*s)/3
def c3 (s : ℝ) := 2*s
def c4 (r : ℝ) := -2*r/3
def H3 (p q r s u v : ℝ) := c1 p q s*u^3+c3 s*u*v^2+c4 r*v^3
def c0Q (p q r s : ℝ) := p^2/2+p*q/2+3*p*s/2+q*s-r^2/2+s^2
def c1Q (q r s : ℝ) := -q*r/4-r*s/4
def c2Q (p r s : ℝ) := p*s-r^2+2*s^2
def c3Q (q r s : ℝ) := q*r/4-7*r*s/4
def H4 (p q r s u v : ℝ) :=
  c0Q p q r s*u^4+c1Q q r s*u^3*v+c2Q p r s*u^2*v^2+c3Q q r s*u*v^3

def hopfEnergy (p q r s u v : ℝ) := H2 u v+H3 p q r s u v+H4 p q r s u v
def H3u (p q s u v : ℝ) := 3*c1 p q s*u^2+c3 s*v^2
def H3v (r s u v : ℝ) := 2*c3 s*u*v+3*c4 r*v^2
def H4u (p q r s u v : ℝ) :=
  4*c0Q p q r s*u^3+3*c1Q q r s*u^2*v+2*c2Q p r s*u*v^2+c3Q q r s*v^3
def H4v (p q r s u v : ℝ) :=
  c1Q q r s*u^3+2*c2Q p r s*u^2*v+3*c3Q q r s*u*v^2

def hopfFieldU (p u v : ℝ) := -v+p*u*v
def hopfFieldV (q r s u v : ℝ) := u+q*u^2+r*u*v+s*v^2
def quarticCoef (q r s : ℝ) := -r*(q+s)/4
def quinticRemainder (p q r s u v : ℝ) :=
  H4u p q r s u v*(p*u*v) + H4v p q r s u v*(q*u^2+r*u*v+s*v^2)
def hopfEnergyDerivative (p q r s u v : ℝ) :=
  (2*u+H3u p q s u v+H4u p q r s u v)*hopfFieldU p u v+
  (2*v+H3v r s u v+H4v p q r s u v)*hopfFieldV q r s u v

theorem exact_hopf_energy_derivative (p q r s u v : ℝ) :
    hopfEnergyDerivative p q r s u v =
       quarticCoef q r s*(u^2+v^2)^2+quinticRemainder p q r s u v := by
  unfold hopfEnergyDerivative quarticCoef quinticRemainder hopfFieldU hopfFieldV
    H3u H3v H4u H4v c1 c3 c4 c0Q c1Q c2Q c3Q
  ring

theorem energy_H2_scale (u v ρ : ℝ) : H2 (ρ*u) (ρ*v)=ρ^2*H2 u v := by unfold H2; ring
theorem energy_H3_scale (p q r s u v ρ : ℝ) :
    H3 p q r s (ρ*u) (ρ*v)=ρ^3*H3 p q r s u v := by unfold H3; ring
theorem energy_H4_scale (p q r s u v ρ : ℝ) :
    H4 p q r s (ρ*u) (ρ*v)=ρ^4*H4 p q r s u v := by unfold H4; ring
theorem remainder_scale (p q r s u v ρ : ℝ) :
    quinticRemainder p q r s (ρ*u) (ρ*v)=ρ^5*quinticRemainder p q r s u v := by
  unfold quinticRemainder H4u H4v; ring

def scaledHopfEnergy (p q r s : ℝ) (z : ℝ×ℝ) (ρ : ℝ) :=
  H2 z.1 z.2+ρ*H3 p q r s z.1 z.2+ρ^2*H4 p q r s z.1 z.2
def scaledHopfDerivative (p q r s : ℝ) (z : ℝ×ℝ) (ρ : ℝ) :=
  quarticCoef q r s*(H2 z.1 z.2)^2 + ρ*quinticRemainder p q r s z.1 z.2

theorem scaled_energy_continuous (p q r s : ℝ) :
    Continuous (fun z : (ℝ×ℝ)×ℝ=>scaledHopfEnergy p q r s z.1 z.2) := by
  unfold scaledHopfEnergy H2 H3 H4
  fun_prop

theorem scaled_deriv_continuous (p q r s : ℝ) :
    Continuous (fun z : (ℝ×ℝ)×ℝ=>scaledHopfDerivative p q r s z.1 z.2) := by
  unfold scaledHopfDerivative H2 quinticRemainder H4u H4v
  fun_prop

theorem hopf_energy_scale (p q r s : ℝ) (z : ℝ×ℝ) (ρ : ℝ) :
    hopfEnergy p q r s (ρ•z).1 (ρ•z).2=ρ^2*scaledHopfEnergy p q r s z ρ := by
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  unfold hopfEnergy scaledHopfEnergy
  rw [energy_H2_scale,energy_H3_scale,energy_H4_scale]
  ring
theorem hopf_derivative_scale (p q r s : ℝ) (z : ℝ×ℝ) (ρ : ℝ) :
    hopfEnergyDerivative p q r s (ρ•z).1 (ρ•z).2=ρ^4*scaledHopfDerivative p q r s z ρ := by
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [exact_hopf_energy_derivative,remainder_scale]
  unfold scaledHopfDerivative H2
  ring

theorem hopf_energy_local_dissipation (p q r s : ℝ) (hc : quarticCoef q r s<0) :
    ∃ ε>0, ∀ z : ℝ×ℝ, z≠0 → ‖z‖<ε →
      0<hopfEnergy p q r s z.1 z.2 ∧ hopfEnergyDerivative p q r s z.1 z.2<0 := by
  let K := Metric.sphere (0:ℝ×ℝ) 1
  let O := {z : (ℝ×ℝ)×ℝ | 0<scaledHopfEnergy p q r s z.1 z.2 ∧ scaledHopfDerivative p q r s z.1 z.2<0}
  have ho : IsOpen O :=
    (isOpen_Ioi.preimage (scaled_energy_continuous p q r s)).inter
      (isOpen_Iio.preimage (scaled_deriv_continuous p q r s))
  have hK : IsCompact K := isCompact_sphere _ _
  have hsub : K ×ˢ ({0} : Set ℝ) ⊆ O := by
    intro z hz
    have hnorm : ‖z.1‖=1 := by
      have hh : z.1∈Metric.sphere (0:ℝ×ℝ) 1 := hz.1
      rwa [Metric.mem_sphere,dist_zero_right] at hh
    have hp : z.1≠0 := by intro h; rw [h,norm_zero] at hnorm; norm_num at hnorm
    have h2 : z.2=0 := hz.2
    have hne : z.1.1≠0 ∨ z.1.2≠0 := by
      classical
      by_contra! h
      exact hp (Prod.ext h.1 h.2)
    have hpos : 0<H2 z.1.1 z.1.2 := by
      unfold H2
      rcases hne with h | h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
    change 0<scaledHopfEnergy p q r s z.1 z.2 ∧ scaledHopfDerivative p q r s z.1 z.2<0
    rw [h2]
    simp only [scaledHopfEnergy,scaledHopfDerivative,zero_mul,zero_pow (by norm_num : 2≠0),add_zero]
    exact ⟨hpos,mul_neg_of_neg_of_pos hc (sq_pos_of_pos hpos)⟩
  obtain ⟨W,V,hWo,hVo,hKW,hV,hWV⟩ := generalized_tube_lemma hK isCompact_singleton ho hsub
  have hvn : V∈𝓝 (0:ℝ) := hVo.mem_nhds (hV (by simp))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hvn
  refine ⟨ε,hε,?_⟩
  intro z hn hz
  let ρ := ‖z‖
  have hρ : 0<ρ := norm_pos_iff.mpr hn
  let z' := ρ⁻¹ • z
  have hp1 : ‖z'‖=1 := by
    unfold z'
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ)]
    exact inv_mul_cancel₀ (ne_of_gt hρ)
  have hpK : z'∈K := by unfold K; rw [Metric.mem_sphere,dist_zero_right,hp1]
  have hparam : ρ∈V := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hρ]
    exact hz
  have hpos : 0<scaledHopfEnergy p q r s z' ρ ∧ scaledHopfDerivative p q r s z' ρ<0 :=
    hWV (show (z',ρ)∈W ×ˢ V from ⟨hKW hpK,hparam⟩)
  have hre : ρ • z'=z := by unfold z'; rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hρ),one_smul]
  rw [←hre,hopf_energy_scale,hopf_derivative_scale]
  exact ⟨mul_pos (by positivity) hpos.1,mul_neg_of_pos_of_neg (by positivity) hpos.2⟩

def hpCoef (b : ℝ) := -(b-1)
def hqCoef (a b : ℝ) := -(b-1)*(a-1)/(b-a)
def hrCoef (a b : ℝ) := -2*(b-1)*Real.sqrt (b-1)/(b-a)
def hsCoef (a b : ℝ) := -(b-1)/(b-a)

theorem actual_quartic_coefficient_neg (a b : ℝ) (ha : 1<a) (hb : a<b) :
    quarticCoef (hqCoef a b) (hrCoef a b) (hsCoef a b)<0 := by
  have hR : 0<b-1 := sub_pos.mpr (lt_trans ha hb)
  have hd : 0<b-a := sub_pos.mpr hb
  have hS : 0<Real.sqrt (b-1) := Real.sqrt_pos.mpr hR
  have hq : hqCoef a b<0 := by unfold hqCoef; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ha)) hd
  have hr : hrCoef a b<0 := by unfold hrCoef; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hR) hS) hd
  have hs : hsCoef a b<0 := by unfold hsCoef; exact div_neg_of_neg_of_pos (by linarith) hd
  unfold quarticCoef
  have h : 0<hrCoef a b*(hqCoef a b+hsCoef a b) := mul_pos_of_neg_of_neg hr (by linarith)
  apply div_neg_of_neg_of_pos _ (by norm_num)
  linarith

#print axioms exact_hopf_energy_derivative
#print axioms hopf_energy_local_dissipation
#print axioms actual_quartic_coefficient_neg
end
end SevenHomoclinic

