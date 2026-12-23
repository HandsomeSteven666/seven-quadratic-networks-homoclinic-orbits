import CycleMean
import TurningTimes
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem periodic_no_upcrossings (F D : ℝ→ℝ) (T : ℝ) (hT : 0<T)
    (hp : Function.Periodic F T) (hd : ∀ t,HasDerivAt F (D t) t)
    (hpos : ∀ t,F t=0→0<D t) : ∀ t,F t≠0 := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun t=>(hd t).continuousAt)
  intro t ht
  obtain ⟨s,hs,hs0,hno⟩ := first_later_turn F hc t (D t) (hd t) ht (ne_of_gt (hpos t ht))
    ⟨t+T,by linarith,by rw [hp t,ht]⟩
  have hh := (consecutive_turn_sign F hc t s (D t) (D s) hs (hd t) (hd s) ht hs0
    (ne_of_gt (hpos t ht)) (ne_of_gt (hpos s hs0)) hno).1 (hpos t ht)
  exact (not_lt_of_ge (le_of_lt (hpos s hs0))) hh.1

theorem periodic_strict_saddle_strip (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) :
    ∀ t,a*p.Y t<p.X t := by
  let F := fun t=>p.X t-a*p.Y t
  let D := fun t=>f a b A (p.X t) (p.Y t)-a*g (p.X t) (p.Y t)
  have hp : Function.Periodic F p.T := by intro t; unfold F; rw [p.periodicX t,p.periodicY t]
  have hd (t : ℝ) : HasDerivAt F (D t) t := (p.dX t).sub ((p.dY t).const_mul a)
  have hpos (t : ℝ) (ht : F t=0) : 0<D t := by
    have ht' : p.X t=a*p.Y t := sub_eq_zero.mp ht
    have hY := (strict_periodic_rectangle a b A ha hb hA p hn t).2
    unfold D f g
    rw [ht',sub_self,mul_zero,zero_mul,zero_sub]
    have hpY := p.positiveY t
    have hY' := (lt_div_iff₀ (sub_pos.mpr ha)).mp hY
    have hh : a*p.Y t-p.Y t-1<0 := by nlinarith
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg hpY hh))
  have hno := periodic_no_upcrossings F D p.T p.posT hp hd hpos
  have hyc : Continuous p.Y := continuous_iff_continuousAt.mpr (fun t=>(p.dY t).continuousAt)
  obtain ⟨ty,hmax⟩ := periodic_max_exists p.Y p.T p.posT p.periodicY hyc
  have hg : g (p.X ty) (p.Y ty)=0 :=
    (p.dY ty).deriv.symm.trans ((isMaxOn_univ_iff.mpr hmax).isLocalMax (by simp)).deriv_eq_zero
  have hg' := (mul_eq_zero.mp hg).resolve_left (ne_of_gt (p.positiveY ty))
  have hY := (strict_periodic_rectangle a b A ha hb hA p hn ty).2
  have hY' := (lt_div_iff₀ (sub_pos.mpr ha)).mp hY
  have hF : 0<F ty := by unfold F; linarith
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun t=>(hd t).continuousAt)
  intro t
  apply sub_pos.mp
  change 0<F t
  by_contra! h
  rcases le_total t ty with hh|hh
  · obtain ⟨s,hs,he⟩ := intermediate_value_Icc hh hc.continuousOn ⟨h,le_of_lt hF⟩
    exact hno s he
  · obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hh hc.continuousOn ⟨h,le_of_lt hF⟩
    exact hno s he

#print axioms periodic_no_upcrossings
#print axioms periodic_strict_saddle_strip
end
end SevenHomoclinic
