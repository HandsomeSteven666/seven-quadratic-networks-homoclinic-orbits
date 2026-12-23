import PrimitiveCycle
open Set Filter
open scoped Topology
namespace SevenHomoclinic
noncomputable section

def cycleTurnVec {a b A : ℝ} (p : PositivePeriodic a b A) (t : ℝ) :=
  (cycleLogY p t+1+(1-cycleXi p t),cycleLogY p t)

theorem cycle_turn_gap {a b A : ℝ} (p : PositivePeriodic a b A) (t : ℝ) :
    heightGap (cycleTurnVec p t)=1-cycleXi p t := by unfold heightGap cycleTurnVec; dsimp; ring

theorem cycle_turn_cont (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) : Continuous (cycleTurnVec p) := by
  have hξ : Continuous (cycleXi p) := continuous_iff_continuousAt.mpr
    (fun t=>((cycle_projective_derivatives a b A ha hb hA p hn t).2.1).continuousAt)
  have hy : Continuous (cycleLogY p) := continuous_iff_continuousAt.mpr
    (fun t=>((cycle_projective_derivatives a b A ha hb hA p hn t).2.2).continuousAt)
  unfold cycleTurnVec
  exact ((hy.add continuous_const).add (continuous_const.sub hξ)).prodMk hy

theorem cycle_turn_injective_at (a b A : ℝ) (ha : 1<a) (hb : a<b)
    (p q : PositivePeriodic a b A) (s t : ℝ)
    (h : cycleTurnVec p s=cycleTurnVec q t) : cycleVec p s=cycleVec q t := by
  obtain ⟨hq,he,_,_,hC,_,_,_⟩ := proj_parameters a b ha hb
  have hY : cycleLogY p s=cycleLogY q t := congrArg Prod.snd h
  have hX := congrArg Prod.fst h
  dsimp [cycleTurnVec] at hX
  have hxi : cycleXi p s=cycleXi q t := by linarith
  unfold cycleLogY projLogY at hY
  have h1 : 0<2*projQ a b/(projC a b*p.X s) := div_pos (mul_pos (by norm_num) hq) (mul_pos hC (p.positiveX s))
  have h2 : 0<2*projQ a b/(projC a b*q.X t) := div_pos (mul_pos (by norm_num) hq) (mul_pos hC (q.positiveX t))
  -- derive equality of physical X using exponentiation of the log equality
  have heq := congrArg Real.exp hY
  rw [Real.exp_log h1,Real.exp_log h2] at heq
  have hxs := p.positiveX s
  have hxt := q.positiveX t
  have hx : p.X s=q.X t := by
    field_simp [ne_of_gt hC,ne_of_gt hxs,ne_of_gt hxt] at heq
    nlinarith [mul_pos hq hC]
  unfold cycleXi projXi at hxi
  rw [hx] at hxi
  have hys := q.positiveX t
  have hy : p.Y s=q.Y t := by
    field_simp [ne_of_gt he,ne_of_gt hys] at hxi
    nlinarith [hq]
  exact Prod.ext hx hy

theorem cycle_turn_deriv (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) (t : ℝ) :
    let H := fun t=>heightGap (cycleTurnVec p t)
    let e := projEps a b
    let θ := projTheta a b A
    let C := projC a b
    HasDerivAt H (-(cycleSpeed p t*(θ*C*(Real.exp (cycleLogY p t)-1)-
      lienardF e θ (cycleXi p t)))) t := by
  intro H e θ C
  have hh := ((cycle_projective_derivatives a b A ha hb hA p hn t).2.1).const_sub 1
  convert hh using 1
  funext s
  exact cycle_turn_gap p s

theorem cycle_turn_sign (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) (t : ℝ)
    (h : heightGap (cycleTurnVec p t)=0) :
    ((cycleTurnVec p t).2<0 ∧ 0<deriv (fun t=>heightGap (cycleTurnVec p t)) t) ∨
    (0<(cycleTurnVec p t).2 ∧ deriv (fun t=>heightGap (cycleTurnVec p t)) t<0) := by
  have hξ : cycleXi p t=1 := by rw [cycle_turn_gap] at h; linarith
  have hd := cycle_turn_deriv a b A ha hb hA p hn t
  dsimp only at hd
  rw [hξ] at hd
  have hF : lienardF (projEps a b) (projTheta a b A) 1=0 := by unfold lienardF; ring
  rw [hF,sub_zero] at hd
  have hw := (cycle_projective_derivatives a b A ha hb hA p hn t).1
  obtain ⟨hq,he,_,_,hC,_,_,_⟩ := proj_parameters a b ha hb
  have hθ : 0<projTheta a b A := one_div_pos.mpr (mul_pos hA (sub_pos.mpr hb))
  have hy : cycleLogY p t≠0 := by
    intro hy
    have hs := periodic_strict_saddle_strip a b A ha hb hA p hn t
    have hv := proj_vector_actual a b A (p.X t) (p.Y t) ha hb hA (p.positiveX t) (p.positiveY t) hs
    change _ ∧ _ at hv
    have hxi' : projXi (projQ a b) (projEps a b) (p.X t) (p.Y t)=1 := hξ
    have hy' : projLogY (projQ a b) (projC a b) (p.X t)=0 := hy
    simp only [hxi',hy',Real.exp_zero,sub_self,mul_zero,zero_sub,hF,neg_zero] at hv
    have hg0 : projGamma (projEps a b) 1=0 := by unfold projGamma; ring_nf
    rw [hg0,neg_zero,mul_zero] at hv
    have hf0 : f a b A (p.X t) (p.Y t)=0 := by
      have hh := hv.2
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right (ne_of_gt (p.positiveX t)))
    rw [hf0,mul_zero,zero_sub] at hv
    have hgg : g (p.X t) (p.Y t)=0 := by
      have hh := hv.1
      have h1 := (div_eq_zero_iff.mp hh).resolve_right (ne_of_gt he)
      have h2 := neg_eq_zero.mp h1
      exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt (div_pos (by positivity) (p.positiveX t)))
    rcases periodic_never_hits_equilibrium a b A p hn t with hn|hn
    · exact hn hf0
    · exact hn hgg
  rw [hd.deriv]
  change (cycleLogY p t<0 ∧ _) ∨ (0<cycleLogY p t ∧ _)
  rcases lt_or_gt_of_ne hy with h|h
  · left
    have he := Real.exp_lt_exp.mpr h
    rw [Real.exp_zero] at he
    exact ⟨h,neg_pos.mpr (mul_neg_of_pos_of_neg hw (mul_neg_of_pos_of_neg (mul_pos hθ hC) (sub_neg.mpr he)))⟩
  · right
    have he := Real.exp_lt_exp.mpr h
    rw [Real.exp_zero] at he
    exact ⟨h,neg_neg_of_pos (mul_pos hw (mul_pos (mul_pos hθ hC) (sub_pos.mpr he)))⟩

#print axioms cycle_turn_injective_at
#print axioms cycle_turn_sign
end
end SevenHomoclinic
