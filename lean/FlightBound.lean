import ExtremaLimits
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem compact_positive_perturbation {K : Set (ℝ×ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (P Q : (ℝ×ℝ)→ℝ) (hP : Continuous P) (hQ : Continuous Q)
    (hp : ∀ z∈K,0≤P z) (hzero : ∀ z∈K,P z=0→0<Q z) :
    ∃ c>0, ∃ μ>0, ∀ z∈K, μ≤P z+c*Q z := by
  let N := K ∩ {z : ℝ×ℝ | Q z≤0}
  have hN : IsCompact N := hK.inter_right (isClosed_le hQ continuous_const)
  have hpos : ∃ c>0, ∀ z∈K,0<P z+c*Q z := by
    by_cases hn : N.Nonempty
    · obtain ⟨y,hy,hmin⟩ := hN.exists_isMinOn hn hP.continuousOn
      have hpy : 0<P y := lt_of_le_of_ne (hp y hy.1)
        (fun he=> (not_lt_of_ge hy.2) (hzero y hy.1 he.symm))
      obtain ⟨w,hw,hqmin⟩ := hN.exists_isMinOn hn hQ.continuousOn
      let c := P y/(2*(|Q w|+1))
      have hc : 0<c := div_pos hpy (by positivity)
      refine ⟨c,hc,?_⟩
      intro z hz
      by_cases hq : Q z≤0
      · have hzN : z∈N := ⟨hz,hq⟩
        have h1 := hmin hzN
        have h2 := hqmin hzN
        change P y≤P z at h1
        change Q w≤Q z at h2
        have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (Q w)) (le_of_lt hc)
        have h4 := mul_le_mul_of_nonneg_left h2 (le_of_lt hc)
        have he : c*(2*(|Q w|+1))=P y := by unfold c; field_simp
        nlinarith
      · exact add_pos_of_nonneg_of_pos (hp z hz) (mul_pos hc (lt_of_not_ge hq))
    · refine ⟨1,by norm_num,?_⟩
      intro z hz
      have hq : 0<Q z := lt_of_not_ge (fun h=>hn ⟨z,hz,h⟩)
      exact add_pos_of_nonneg_of_pos (hp z hz) (mul_pos one_pos hq)
  obtain ⟨c,hc,hpos⟩ := hpos
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hne (hP.add (continuous_const.mul hQ)).continuousOn
  exact ⟨c,hc,P z+c*Q z,hpos z hz,fun x hx=>hmin hx⟩

def flightW (b c σ : ℝ) (z : ℝ×ℝ) := σ*z.2-c*(z.2-Sy b)*heightGap z

def flightP (σ : ℝ) (z : ℝ×ℝ) := σ*g z.1 z.2
def flightQ (a b A : ℝ) (z : ℝ×ℝ) :=
  -(g z.1 z.2*heightGap z+(z.2-Sy b)*(f a b A z.1 z.2-g z.1 z.2))

def flightK (a b ε ξ cap σ : ℝ) : Set (ℝ×ℝ) :=
  endpointK a b ε ξ ∩ {z | z.2≤cap ∧ 0≤σ*heightGap z}

theorem flightK_compact (a b ε ξ cap σ : ℝ) : IsCompact (flightK a b ε ξ cap σ) := by
  have hc : Continuous (fun z : ℝ×ℝ=>σ*heightGap z) := by unfold heightGap; fun_prop
  exact (endpointK_compact a b ε ξ).inter_right
    ((isClosed_le continuous_snd continuous_const).inter (isClosed_le continuous_const hc))

theorem flightP_Q (a b A ε ξ cap σ : ℝ)
    (ha : 1<a) (hb : a<b) (hA : 0<A) (hε : 0<ε) (hξ : 0<ξ)
    (hcap : cap<Sy a) (hσ : σ=1 ∨ σ= -1) :
    (∀ z∈flightK a b ε ξ cap σ,0≤flightP σ z) ∧
    (∀ z∈flightK a b ε ξ cap σ,flightP σ z=0→0<flightQ a b A z) := by
  constructor
  · intro z hz
    have hh := hz.2.2
    have hp := hε.trans_le hz.1.2.2.1
    unfold flightP g heightGap at *
    nlinarith [mul_nonneg (le_of_lt hp) hh]
  · intro z hz hzero
    have hp := hε.trans_le hz.1.2.2.1
    have hσ0 : σ≠0 := by rcases hσ with h|h <;> rw [h] <;> norm_num
    have hG : g z.1 z.2=0 := (mul_eq_zero.mp hzero).resolve_left hσ0
    have haxis : heightGap z=0 := (mul_eq_zero.mp hG).resolve_left (ne_of_gt hp)
    have hh := hz.1.2.2.2.2
    rw [axis_focus_distance b (ha.trans hb) _ haxis] at hh
    have hn : z.2≠Sy b := by intro he; rw [he,sub_self,abs_zero] at hh; linarith
    have hy : z.2<Sy a := hz.2.1.trans_lt hcap
    have h1 : 0<1-(a-1)*z.2 := by
      have he := (lt_div_iff₀ (sub_pos.mpr ha)).mp hy
      linarith
    have hf := (heightGap_on_axis a b A z haxis).2
    unfold flightQ
    rw [hG,zero_mul,zero_add,sub_zero,hf]
    rcases lt_or_gt_of_ne hn with h|h
    · have h2 : 0<1-(b-1)*z.2 := by
        have he := (lt_div_iff₀ (sub_pos.mpr (ha.trans hb))).mp h
        linarith
      exact neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr h) (mul_pos (mul_pos hA h1) h2))
    · have h2 : 1-(b-1)*z.2<0 := by
        have he := (div_lt_iff₀ (sub_pos.mpr (ha.trans hb))).mp h
        linarith
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr h) (mul_neg_of_pos_of_neg (mul_pos hA h1) h2))

theorem flightW_deriv (a b A c σ : ℝ) (u : ℝ→(ℝ×ℝ))
    (hu : ∀ t,HasDerivAt u (normalField a b A (u t)) t) (t : ℝ) :
    HasDerivAt (fun t=>flightW b c σ (u t))
      (flightP σ (u t)+c*flightQ a b A (u t)) t := by
  have hy : HasDerivAt (fun t=>(u t).2) (g (u t).1 (u t).2) t := (hu t).snd
  have hH := heightGap_deriv a b A u hu t
  have hh := (hy.const_mul σ).sub (((hy.sub_const (Sy b)).mul hH).const_mul c)
  convert hh using 1
  · funext t
    unfold flightW
    ring
  · unfold flightP flightQ
    ring

theorem flight_duration_bound (a b A ε ξ cap σ : ℝ)
    (ha : 1<a) (hb : a<b) (hA : 0<A) (hε : 0<ε) (hξ : 0<ξ)
    (hcap : cap<Sy a) (hσ : σ=1 ∨ σ= -1) (hne : (flightK a b ε ξ cap σ).Nonempty) :
    ∃ M>0,∀ (u : ℝ→(ℝ×ℝ)) (hu : ∀ t,HasDerivAt u (normalField a b A (u t)) t)
      (s t : ℝ),s≤t → (∀ r∈Icc s t,u r∈flightK a b ε ξ cap σ) → t-s≤M := by
  let K := flightK a b ε ξ cap σ
  have hK := flightK_compact a b ε ξ cap σ
  have hP : Continuous (flightP σ) := by unfold flightP g; fun_prop
  have hQ : Continuous (flightQ a b A) := by unfold flightQ f g heightGap; fun_prop
  obtain ⟨c,hc,μ,hμ,hpos⟩ := compact_positive_perturbation hK hne _ _ hP hQ
    (flightP_Q a b A ε ξ cap σ ha hb hA hε hξ hcap hσ).1
    (flightP_Q a b A ε ξ cap σ ha hb hA hε hξ hcap hσ).2
  have hW : Continuous (flightW b c σ) := by unfold flightW heightGap; fun_prop
  obtain ⟨w,hw,hmax⟩ := hK.exists_isMaxOn hne hW.abs.continuousOn
  let M := (2*|flightW b c σ w|+1)/μ
  have hMp : 0<M := div_pos (by positivity) hμ
  refine ⟨M,hMp,?_⟩
  intro u hu s t hst hKtraj
  let F := fun q=>flightW b c σ (u q)-μ*q
  have hd (q : ℝ) : HasDerivAt F
      (flightP σ (u q)+c*flightQ a b A (u q)-μ) q := by
    have h : HasDerivAt (fun r : ℝ=>μ*r) μ q := by simpa using (hasDerivAt_id q).const_mul μ
    exact (flightW_deriv a b A c σ u hu q).sub h
  have hcF : Continuous F := continuous_iff_continuousAt.mpr (fun q=>(hd q).continuousAt)
  have hm : MonotoneOn F (Icc s t) := monotoneOn_of_deriv_nonneg (convex_Icc s t) hcF.continuousOn
    (fun q _=>(hd q).differentiableAt.differentiableWithinAt)
    (fun q hq=>by rw [(hd q).deriv]; linarith [hpos (u q) (hKtraj q (interior_subset hq))])
  have hi := hm ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst
  have h1 := hmax (hKtraj s ⟨le_rfl,hst⟩)
  have h2 := hmax (hKtraj t ⟨hst,le_rfl⟩)
  change |flightW b c σ (u s)|≤|flightW b c σ w| at h1
  change |flightW b c σ (u t)|≤|flightW b c σ w| at h2
  apply (le_div_iff₀ hμ).mpr
  dsimp [M,F] at hi ⊢
  nlinarith [neg_abs_le (flightW b c σ (u s)),le_abs_self (flightW b c σ (u t)),h1,h2]

#print axioms compact_positive_perturbation
#print axioms flightP_Q
#print axioms flight_duration_bound
end
end SevenHomoclinic
