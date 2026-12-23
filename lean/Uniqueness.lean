import HomHigh
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def vectorField (a b A : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (f a b A z.1 z.2,g z.1 z.2)

theorem vectorField_C1 (a b A : ℝ) : ContDiff ℝ 1 (vectorField a b A) := by
  unfold vectorField f g
  fun_prop

theorem global_solution_unique
    (F : (ℝ×ℝ)→(ℝ×ℝ)) (hF : ContDiff ℝ 1 F)
    (u v : ℝ→(ℝ×ℝ)) (du : ∀ t, HasDerivAt u (F (u t)) t)
    (dv : ∀ t, HasDerivAt v (F (v t)) t) (t0 : ℝ) (h0 : u t0=v t0) : u=v := by
  let s := {t | u t=v t}
  have hu : Continuous u := continuous_iff_continuousAt.mpr (fun t=>(du t).continuousAt)
  have hv : Continuous v := continuous_iff_continuousAt.mpr (fun t=>(dv t).continuousAt)
  have hs : IsClosed s := isClosed_eq hu hv
  have ho : IsOpen s := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hEq : u t=v t := ht
    obtain ⟨K,N,hN,hLip⟩ := (hF.contDiffAt (x:=u t)).exists_lipschitzOnWith
    have huN : ∀ᶠ z in 𝓝 t, u z∈N := hu.continuousAt hN
    have hvN : ∀ᶠ z in 𝓝 t, v z∈N := hv.continuousAt (hEq ▸ hN)
    have hloc := ODE_solution_unique_of_eventually
      (v:=fun _=>F) (s:=fun _=>N) (K:=K) (t₀:=t)
      (Eventually.of_forall (fun _=>hLip))
      (huN.mono (fun z hz=> ⟨du z,hz⟩)) (hvN.mono (fun z hz=>⟨dv z,hz⟩)) hEq
    exact hloc
  have hall : s=univ := (isClopen_iff.mp ⟨hs,ho⟩).resolve_left
    (by intro h; have : t0∈s:=h0; rw [h] at this; exact this)
  funext t
  have ht : t∈s := by rw [hall]; trivial
  exact ht

theorem equilibrium_hit_constant (a b A : ℝ) (X Y : ℝ→ℝ)
    (dX : ∀ t, HasDerivAt X (f a b A (X t) (Y t)) t)
    (dY : ∀ t, HasDerivAt Y (g (X t) (Y t)) t)
    (t0 : ℝ) (hf : f a b A (X t0) (Y t0)=0) (hg : g (X t0) (Y t0)=0) :
    ∀ t, X t=X t0 ∧ Y t=Y t0 := by
  let u := fun t => (X t,Y t)
  let v := fun _ : ℝ => (X t0,Y t0)
  have hu (t : ℝ) : HasDerivAt u (vectorField a b A (u t)) t := (dX t).prodMk (dY t)
  have hv (t : ℝ) : HasDerivAt v (vectorField a b A (v t)) t := by
    have hh : vectorField a b A (v t)=0 := by unfold vectorField v; simp [hf,hg]
    rw [hh]
    exact hasDerivAt_const t _
  have he := global_solution_unique (vectorField a b A) (vectorField_C1 a b A) u v hu hv t0 rfl
  intro t
  have h := congrFun he t
  exact Prod.mk.inj h

/-- Local existence of actual trajectories through any initial point of
the normalized planar polynomial system. -/
theorem local_ode_solution (a b A t0 x0 y0 : ℝ) :
    ∃ ε > 0, ∃ X Y : ℝ→ℝ, X t0=x0 ∧ Y t0=y0 ∧
      ∀ t∈Ioo (t0-ε) (t0+ε), HasDerivAt X (f a b A (X t) (Y t)) t ∧
        HasDerivAt Y (g (X t) (Y t)) t := by
  obtain ⟨u,hu,ε,hε,hu'⟩ :=
    exists_forall_hasDerivAt_Ioo_eq_of_contDiff t0 (x₀:=(x0,y0)) (vectorField_C1 a b A)
  refine ⟨ε,hε,fun t=>(u t).1,fun t=>(u t).2,congrArg Prod.fst hu,congrArg Prod.snd hu,?_⟩
  intro t ht
  exact ⟨(hu' t ht).fst,(hu' t ht).snd⟩

theorem homoclinic_never_hits_equilibrium (a b A : ℝ)
    (p : PositiveHomoclinic (f a b A) g (Sx a) (Sy a)) :
    ∀ t, f a b A (p.X t) (p.Y t) ≠0 ∨ g (p.X t) (p.Y t)≠0 := by
  classical
  intro t
  by_contra! h
  have hc := equilibrium_hit_constant a b A p.X p.Y p.dX p.dY t h.1 h.2
  have hX : p.X=fun _=>p.X t := funext fun z=>(hc z).1
  have hY : p.Y=fun _=>p.Y t := funext fun z=>(hc z).2
  have hxt : p.X t=Sx a := by
    have hh := p.Xtop
    rw [hX] at hh
    exact tendsto_nhds_unique tendsto_const_nhds hh
  have hyt : p.Y t=Sy a := by
    have hh := p.Ytop
    rw [hY] at hh
    exact tendsto_nhds_unique tendsto_const_nhds hh
  obtain ⟨z,hz⟩ := p.distinct
  exact hz.elim (fun h=>h ((hc z).1.trans hxt)) (fun h=>h ((hc z).2.trans hyt))

#print axioms global_solution_unique
#print axioms equilibrium_hit_constant
#print axioms local_ode_solution
#print axioms homoclinic_never_hits_equilibrium
end
end SevenHomoclinic

