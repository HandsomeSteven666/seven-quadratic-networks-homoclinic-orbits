import DampingIntegral
open Set Filter
open scoped Topology
namespace SevenHomoclinic
noncomputable section

def cycleVec {a b A : ℝ} (p : PositivePeriodic a b A) (t : ℝ) := (p.X t,p.Y t)

theorem cycle_vec_deriv {a b A : ℝ} (p : PositivePeriodic a b A) (t : ℝ) :
    HasDerivAt (cycleVec p) (vectorField a b A (cycleVec p t)) t :=
  (p.dX t).prodMk (p.dY t)

theorem cycle_vec_cont {a b A : ℝ} (p : PositivePeriodic a b A) : Continuous (cycleVec p) :=
  continuous_iff_continuousAt.mpr (fun t=>(cycle_vec_deriv p t).continuousAt)

theorem cycle_vec_periodic {a b A : ℝ} (p : PositivePeriodic a b A) :
    Function.Periodic (cycleVec p) p.T := fun t=>Prod.ext (p.periodicX t) (p.periodicY t)

theorem cycle_intersection_shift {a b A : ℝ} (p q : PositivePeriodic a b A) (s t : ℝ)
    (h : cycleVec p s=cycleVec q t) :
    ∀ r,cycleVec p (s+r)=cycleVec q (t+r) := by
  let u := fun r=>cycleVec p (s+r)
  let v := fun r=>cycleVec q (t+r)
  have hu (r : ℝ) : HasDerivAt u (vectorField a b A (u r)) r := by
    have ht : HasDerivAt (fun x : ℝ=>s+x) 1 r := (hasDerivAt_id r).const_add s
    have hh := (cycle_vec_deriv p (s+r)).scomp r ht
    simpa [u,Function.comp_def] using hh
  have hv (r : ℝ) : HasDerivAt v (vectorField a b A (v r)) r := by
    have ht : HasDerivAt (fun x : ℝ=>t+x) 1 r := (hasDerivAt_id r).const_add t
    have hh := (cycle_vec_deriv q (t+r)).scomp r ht
    simpa [v,Function.comp_def] using hh
  have he := global_solution_unique _ (vectorField_C1 a b A) u v hu hv 0 (by simpa [u,v] using h)
  intro r
  exact congrFun he r

theorem cycle_period_of_equal {a b A : ℝ} (p : PositivePeriodic a b A) (s t : ℝ)
    (h : cycleVec p s=cycleVec p t) : Function.Periodic (cycleVec p) (t-s) := by
  intro r
  have hh := cycle_intersection_shift p p s t h (r-s)
  rw [show s+(r-s)=r by ring,show t+(r-s)=r+(t-s) by ring] at hh
  exact hh.symm

theorem cycle_no_small_return {a b A : ℝ} (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) :
    ∃ δ>0,∀ t∈Ioo 0 δ,cycleVec p t≠cycleVec p 0 := by
  rcases periodic_never_hits_equilibrium a b A p hn 0 with hf|hg
  · let F := fun t=>p.X t-p.X 0
    have hd : HasDerivAt F (f a b A (p.X 0) (p.Y 0)) 0 := (p.dX 0).sub_const _
    obtain ⟨δ,hδ,hs⟩ := signed_deriv_sides F 0 _ hd (sub_self _) hf
    refine ⟨δ,hδ,?_⟩
    intro t ht he
    have hx : F t=0 := sub_eq_zero.mpr (congrArg Prod.fst he)
    have h := hs t ht.1 ht.2
    rcases lt_or_gt_of_ne hf with hn|hp
    · have hh := (h.2 hn).2
      rw [zero_add,hx] at hh
      exact (lt_irrefl 0) hh
    · have hh := (h.1 hp).2
      rw [zero_add,hx] at hh
      exact (lt_irrefl 0) hh
  · let F := fun t=>p.Y t-p.Y 0
    have hd : HasDerivAt F (g (p.X 0) (p.Y 0)) 0 := (p.dY 0).sub_const _
    obtain ⟨δ,hδ,hs⟩ := signed_deriv_sides F 0 _ hd (sub_self _) hg
    refine ⟨δ,hδ,?_⟩
    intro t ht he
    have hy : F t=0 := sub_eq_zero.mpr (congrArg Prod.snd he)
    have h := hs t ht.1 ht.2
    rcases lt_or_gt_of_ne hg with hn|hp
    · have hh := (h.2 hn).2
      rw [zero_add,hy] at hh
      exact (lt_irrefl 0) hh
    · have hh := (h.1 hp).2
      rw [zero_add,hy] at hh
      exact (lt_irrefl 0) hh

theorem cycle_primitive_period {a b A : ℝ} (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) :
    ∃ T>0,Function.Periodic (cycleVec p) T ∧
      (∀ d,0<d→d<T→cycleVec p d≠cycleVec p 0) ∧
      Set.InjOn (cycleVec p) (Ico 0 T) := by
  obtain ⟨δ,hδ,hno⟩ := cycle_no_small_return p hn
  let S := {t : ℝ | δ≤t ∧ cycleVec p t=cycleVec p 0}
  have hp0 : cycleVec p p.T=cycleVec p 0 := by simpa using (cycle_vec_periodic p) 0
  have hTδ : δ≤p.T := by
    by_contra! h
    exact hno p.T ⟨p.posT,h⟩ hp0
  have hS : S.Nonempty := ⟨p.T,hTδ,hp0⟩
  have hB : BddBelow S := ⟨δ,fun t ht=>ht.1⟩
  have hC : IsClosed S := isClosed_Ici.inter (isClosed_eq (cycle_vec_cont p) continuous_const)
  have hmem : sInf S∈S := by
    have hh := csInf_mem_closure hS hB
    rwa [hC.closure_eq] at hh
  let T := sInf S
  have hTp : 0<T := hδ.trans_le hmem.1
  have hh : Function.Periodic (cycleVec p) T := by
    have he := cycle_period_of_equal p 0 T hmem.2.symm
    simpa using he
  have hmin (d : ℝ) (hd : 0<d) (hdT : d<T) : cycleVec p d≠cycleVec p 0 := by
    intro he
    by_cases h : d<δ
    · exact hno d ⟨hd,h⟩ he
    · exact (not_lt_of_ge (csInf_le hB (show d∈S from ⟨le_of_not_gt h,he⟩))) hdT
  refine ⟨T,hTp,hh,hmin,?_⟩
  intro x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · have hp := cycle_period_of_equal p x y he
    have h0 : cycleVec p (y-x)=cycleVec p 0 := by simpa using hp 0
    exact False.elim (hmin _ (sub_pos.mpr h) (by linarith [hx.1,hy.2]) h0)
  · exact h
  · have hp := cycle_period_of_equal p y x he.symm
    have h0 : cycleVec p (x-y)=cycleVec p 0 := by simpa using hp 0
    exact False.elim (hmin _ (sub_pos.mpr h) (by linarith [hy.1,hx.2]) h0)

#print axioms cycle_intersection_shift
#print axioms cycle_primitive_period
end
end SevenHomoclinic
