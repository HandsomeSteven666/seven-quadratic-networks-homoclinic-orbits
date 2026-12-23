import Uniqueness
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def NonconstantPeriodic {a b A : ℝ} (p : PositivePeriodic a b A) : Prop :=
  ∃ t, p.X t≠p.X 0 ∨ p.Y t≠p.Y 0

theorem periodic_never_hits_equilibrium (a b A : ℝ) (p : PositivePeriodic a b A)
    (hn : NonconstantPeriodic p) :
    ∀ t, f a b A (p.X t) (p.Y t)≠0 ∨ g (p.X t) (p.Y t)≠0 := by
  classical
  intro t
  by_contra! h
  have hc := equilibrium_hit_constant a b A p.X p.Y p.dX p.dY t h.1 h.2
  obtain ⟨z,hz⟩ := hn
  exact hz.elim (fun h=>h ((hc z).1.trans (hc 0).1.symm))
    (fun h=>h ((hc z).2.trans (hc 0).2.symm))

theorem extremum_neq_equilibrium_height (a b A x y : ℝ) (ha : 1<a) (hb : a<b)
    (hxy : x=y+1) (hn : f a b A x y≠0 ∨ g x y≠0) :
    y≠Sy a ∧ y≠Sy b := by
  have hb' : 1<b := lt_trans ha hb
  constructor
  · intro he
    have hx : x=Sx a := by
      rw [he] at hxy
      linarith [(saddle_coords a ha).2.2.1]
    have hf : f a b A x y=0 := by
      rw [hx,he]
      unfold f
      rw [(saddle_coords a ha).2.2.2]
      ring
    have hg : g x y=0 := by unfold g; rw [hxy]; ring
    exact hn.elim (fun h=>h hf) (fun h=>h hg)
  · intro he
    have hx : x=Sx b := by
      rw [he] at hxy
      linarith [(saddle_coords b hb').2.2.1]
    have hf : f a b A x y=0 := by
      rw [hx,he]
      unfold f
      rw [(saddle_coords b hb').2.2.2]
      ring
    have hg : g x y=0 := by unfold g; rw [hxy]; ring
    exact hn.elim (fun h=>h hf) (fun h=>h hg)

theorem strict_max_Y_interval (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) (t : ℝ)
    (hmax : ∀ z, p.Y z≤p.Y t) : Sy b < p.Y t ∧ p.Y t < Sy a := by
  have hxy := X_at_Y_extremum a b A p t (Or.inl ((isMaxOn_univ_iff.mpr hmax).isLocalMax (by simp)))
  have hne := extremum_neq_equilibrium_height a b A (p.X t) (p.Y t) ha hb hxy
    (periodic_never_hits_equilibrium a b A p hn t)
  obtain ⟨hl,hh⟩ := max_Y_interval a b A ha hb hA p t hmax
  exact ⟨lt_of_le_of_ne hl hne.2.symm,lt_of_le_of_ne hh hne.1⟩

theorem strict_periodic_rectangle (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) :
    ∀ t, p.X t < b/(a-1) ∧ p.Y t < Sy a := by
  have hyc : Continuous p.Y := continuous_iff_continuousAt.mpr (fun t => (p.dY t).continuousAt)
  have hxc : Continuous p.X := continuous_iff_continuousAt.mpr (fun t => (p.dX t).continuousAt)
  obtain ⟨ty,hMy⟩ := periodic_max_exists p.Y p.T p.posT p.periodicY hyc
  have hY := (strict_max_Y_interval a b A ha hb hA p hn ty hMy).2
  obtain ⟨tx,hMx⟩ := periodic_max_exists p.X p.T p.posT p.periodicX hxc
  have hl : IsLocalMax p.X tx := (isMaxOn_univ_iff.mpr hMx).isLocalMax (by simp)
  have hx0 : f a b A (p.X tx) (p.Y tx)=0 := (p.dX tx).deriv.symm.trans hl.deriv_eq_zero
  unfold f at hx0
  have hbpos : 0<b := by linarith
  have hbY : b*p.Y tx < b/(a-1) := by
    have hh := mul_lt_mul_of_pos_left ((hMy tx).trans_lt hY) hbpos
    unfold Sy at hh
    convert hh using 1
    ring
  have hx : p.X tx < b/(a-1) := by
    rcases mul_eq_zero.mp hx0 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact False.elim ((ne_of_gt hA) h)
      · have hh : a*p.Y tx≤b*p.Y tx :=
          mul_le_mul_of_nonneg_right (le_of_lt hb) (le_of_lt (p.positiveY tx))
        linarith
    · linarith
  intro t
  exact ⟨(hMx t).trans_lt hx,(hMy t).trans_lt hY⟩

theorem strict_homoclinic_Y_bounds (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositiveHomoclinic (f a b A) g (Sx a) (Sy a)) :
    (∀ t,p.Y t<Sy a) ∧ ∃ t,p.X t=p.Y t+1 ∧ p.Y t<Sy b := by
  obtain ⟨hupper,t,hxy,hY⟩ := homoclinic_Y_bounds a b A ha hb hA p
  refine ⟨?_,t,hxy,?_⟩
  · intro z
    apply lt_of_le_of_ne (hupper z)
    intro he
    have hmax : ∀ t,p.Y t≤p.Y z := fun q=>by rw [he]; exact hupper q
    obtain ⟨hzxy,_⟩ := critical_Y_factors a b A p.X p.Y z (p.positiveY z) p.dX p.dY
      (Or.inl ((isMaxOn_univ_iff.mpr hmax).isLocalMax (by simp)))
    exact (extremum_neq_equilibrium_height a b A (p.X z) (p.Y z) ha hb hzxy
        (homoclinic_never_hits_equilibrium a b A p z)).1 he
  · exact lt_of_le_of_ne hY
      (extremum_neq_equilibrium_height a b A (p.X t) (p.Y t) ha hb hxy
        (homoclinic_never_hits_equilibrium a b A p t)).2

#print axioms strict_periodic_rectangle
#print axioms strict_homoclinic_Y_bounds
end
end SevenHomoclinic

