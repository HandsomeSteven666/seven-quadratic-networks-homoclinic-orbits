import Source
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def scaledSource (a b A0 : ℝ) (p w : ℝ×ℝ) : ℝ :=
  let H := A0*(b-a)*(b-1)
  let D := A0*(b-a)-1
  let e := sourceEps H D
  let u := p.1
  let v := p.2
  let r := w.1
  let A := w.2
  (2*H*u-e*v)*(Sy b*v+r*u*v) +
  (2*v-e*u)*(Sy b*((A*(b-a)-1)*v-A*(b-a)*(b-1)*u)+
     r*(A*(v+(1-a)*u)*(v+(1-b)*u)-u*v))

theorem scaledSource_continuous (a b A0 : ℝ) :
    Continuous (fun z : (ℝ×ℝ)×(ℝ×ℝ) => scaledSource a b A0 z.1 z.2) := by
  unfold scaledSource
  fun_prop

theorem scaledSource_at_zero_pos (a b A0 : ℝ) (ha : 1<a) (hb : a<b)
    (h0 : 1<A0*(b-a)) (p : ℝ×ℝ) (hp : p≠0) :
    0<scaledSource a b A0 p (0,A0) := by
  let H := A0*(b-a)*(b-1)
  let D := A0*(b-a)-1
  have hD : 0<D := sub_pos.mpr h0
  have hH : 0<H := mul_pos (by linarith) (sub_pos.mpr (lt_trans ha hb))
  have he : 0<sourceEps H D := (source_eps_bounds H D hH hD).1
  have hh := source_linear_growth H D p.1 p.2 hH hD
  have hp' : p.1≠0 ∨ p.2≠0 := by
    classical
    by_contra! h
    exact hp (Prod.ext h.1 h.2)
  have hstrict : 0<(sourceEps H D*H*p.1^2+D*p.2^2)/2 := by
    rcases hp' with hp' | hp'
    · have h := mul_pos (mul_pos he hH) (sq_pos_of_ne_zero hp')
      have h2 := mul_nonneg (le_of_lt hD) (sq_nonneg p.2)
      exact div_pos (add_pos_of_pos_of_nonneg h h2) (by norm_num)
    · have h := mul_pos hD (sq_pos_of_ne_zero hp')
      have h2 := mul_nonneg (le_of_lt (mul_pos he hH)) (sq_nonneg p.1)
      exact div_pos (add_pos_of_nonneg_of_pos h2 h) (by norm_num)
  have hlin : 0<linearSourceDerivative H D p.1 p.2 := hstrict.trans_le hh
  have hSy : 0<Sy b := (saddle_coords b (lt_trans ha hb)).2.1
  have hid : scaledSource a b A0 p (0,A0)=Sy b*linearSourceDerivative H D p.1 p.2 := by
    unfold scaledSource linearSourceDerivative
    dsimp [H,D]
    ring
  rw [hid]
  exact mul_pos hSy hlin

theorem scaledSource_scale (a b A0 A r : ℝ) (p : ℝ×ℝ) :
    scaledSource a b A0 (r • p) (1,A)=r^2*scaledSource a b A0 p (r,A) := by
  unfold scaledSource
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem uniform_source_derivative (a b A0 : ℝ) (ha : 1<a) (hb : a<b)
    (h0 : 1<A0*(b-a)) :
    ∃ η>0, ∀ A z, |A-A0|<η → ‖z‖<η → z≠0 → 0<scaledSource a b A0 z (1,A) := by
  let K := Metric.sphere (0:ℝ×ℝ) 1
  let O := {z : (ℝ×ℝ)×(ℝ×ℝ) | 0<scaledSource a b A0 z.1 z.2}
  have ho : IsOpen O := isOpen_Ioi.preimage (scaledSource_continuous a b A0)
  have hK : IsCompact K := isCompact_sphere _ _
  have hsub : K ×ˢ ({(0,A0)} : Set (ℝ×ℝ)) ⊆ O := by
    intro z hz
    have hnorm : ‖z.1‖=1 := by
      have hh : z.1∈Metric.sphere (0:ℝ×ℝ) 1 := hz.1
      rwa [Metric.mem_sphere,dist_zero_right] at hh
    have hp : z.1≠0 := by intro h; rw [h,norm_zero] at hnorm; norm_num at hnorm
    have h2 : z.2=(0,A0) := hz.2
    change 0<scaledSource a b A0 z.1 z.2
    rw [h2]
    exact scaledSource_at_zero_pos a b A0 ha hb h0 z.1 hp
  obtain ⟨W,V,hWo,hVo,hKW,hV,hWV⟩ := generalized_tube_lemma hK isCompact_singleton ho hsub
  have hvn : V∈𝓝 ((0,A0):ℝ×ℝ) := hVo.mem_nhds (hV (by simp))
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hvn
  refine ⟨η,hη,?_⟩
  intro A z hA hz hn
  let r := ‖z‖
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
  have hpos : 0<scaledSource a b A0 p (r,A) := hWV (show (p,(r,A))∈W ×ˢ V from ⟨hKW hpK,hparam⟩)
  have hre : r • p=z := by unfold p; rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hr),one_smul]
  rw [←hre,scaledSource_scale]
  positivity

#print axioms uniform_source_derivative
end
end SevenHomoclinic

