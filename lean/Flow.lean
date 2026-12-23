import GlobalODE
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

structure BoundedField where
  F : (ℝ×ℝ)→(ℝ×ℝ)
  L : NNReal
  C : ℝ
  lip : LipschitzWith L F
  bounded : ∀ z, ‖F z‖≤C

def BoundedField.flow (B : BoundedField) (z : ℝ×ℝ) : ℝ→(ℝ×ℝ) :=
  Classical.choose (bounded_lipschitz_global_solution B.F B.L B.C B.lip B.bounded z)

theorem flow_zero (B : BoundedField) (z : ℝ×ℝ) : B.flow z 0=z :=
  (Classical.choose_spec (bounded_lipschitz_global_solution B.F B.L B.C B.lip B.bounded z)).1

theorem flow_deriv (B : BoundedField) (z : ℝ×ℝ) (t : ℝ) :
    HasDerivAt (B.flow z) (B.F (B.flow z t)) t :=
  (Classical.choose_spec (bounded_lipschitz_global_solution B.F B.L B.C B.lip B.bounded z)).2 t

theorem flow_unique (B : BoundedField) (f g : ℝ→(ℝ×ℝ))
    (hf : ∀ t,HasDerivAt f (B.F (f t)) t) (hg : ∀ t,HasDerivAt g (B.F (g t)) t)
    (h0 : f 0=g 0) : f=g := by
  funext t
  let R := |t|+1
  have hR : 0<R := by unfold R; positivity
  have ht : t∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  exact ODE_solution_unique_of_mem_Ioo (v:=fun _=>B.F) (s:=fun _=>univ)
    (K:=B.L) (t₀:=0) (fun _ _=>B.lip.lipschitzOnWith) ⟨by linarith,hR⟩
    (fun z _=>⟨hf z,mem_univ _⟩)
    (fun z _=>⟨hg z,mem_univ _⟩) h0 ht

theorem flow_add (B : BoundedField) (z : ℝ×ℝ) (t s : ℝ) :
    B.flow (B.flow z t) s=B.flow z (t+s) := by
  have he : B.flow (B.flow z t) = fun q => B.flow z (t+q) := by
    exact flow_unique B _ _ (flow_deriv B _) (by
      intro q
      have hq : HasDerivAt (fun x : ℝ => t+x) 1 q := (hasDerivAt_id q).const_add t
      have h := (flow_deriv B z (t+q)).scomp q hq
      simpa [Function.comp_def] using h) (by simp [flow_zero])
  exact congrFun he s

theorem flow_continuous_time (B : BoundedField) (z : ℝ×ℝ) : Continuous (B.flow z) :=
  continuous_iff_continuousAt.mpr (fun t=>(flow_deriv B z t).continuousAt)

theorem flow_dist_le (B : BoundedField) (z w : ℝ×ℝ) (t : ℝ) (ht : 0≤t) :
    dist (B.flow z t) (B.flow w t) ≤ dist z w * Real.exp ((B.L:ℝ)*t) := by
  have hh := dist_le_of_trajectories_ODE (v:=fun _=>B.F) (K:=B.L)
    (a:=0) (b:=t) (δ:=dist z w) (f:=B.flow z) (g:=B.flow w)
    (fun _=>B.lip) (flow_continuous_time B z).continuousOn
    (fun q _=>(flow_deriv B z q).hasDerivWithinAt)
    (flow_continuous_time B w).continuousOn
    (fun q _=>(flow_deriv B w q).hasDerivWithinAt)
    (by simp [flow_zero]) t ⟨ht,le_rfl⟩
  simpa using hh

theorem flow_continuous_init (B : BoundedField) (t : ℝ) (ht : 0≤t) :
    Continuous (fun z=>B.flow z t) := by
  let E := Real.exp ((B.L:ℝ)*t)
  have hE : 0<E := Real.exp_pos _
  apply Metric.continuous_iff.mpr
  intro z ε hε
  refine ⟨ε/E,div_pos hε hE,?_⟩
  intro w hw
  have hh := flow_dist_le B w z t ht
  have hh' := (lt_div_iff₀ hE).mp hw
  exact hh.trans_lt hh'

#print axioms flow_add
#print axioms flow_dist_le
#print axioms flow_continuous_init
end
end SevenHomoclinic
