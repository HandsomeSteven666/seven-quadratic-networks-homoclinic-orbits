import ReturnBox
import Turning
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def sectionPoint (y : ℝ) : ℝ×ℝ := (1+y,y)

structure CycleBox (a b : ℝ) where
  P : ParamFamily
  R : ReturnBox
  openU : IsOpen R.U
  loPos : 0<R.lo
  returnGap : ∀ q t,R.F q t=heightGap ((P.B q.1).flow (sectionPoint q.2) t)
  positivePath : ∀ q∈R.U,∀ t∈Icc 0 R.hi,
    0<((P.B q.1).flow (sectionPoint q.2) t).1 ∧ 0<((P.B q.1).flow (sectionPoint q.2) t).2
  fieldPath : ∀ q∈R.U,∀ t∈Icc 0 R.hi,
    (P.B q.1).F ((P.B q.1).flow (sectionPoint q.2) t)=
      normalField a b q.1 ((P.B q.1).flow (sectionPoint q.2) t)

def CycleBox.displacement {a b : ℝ} (C : CycleBox a b) (q : C.R.U) : ℝ :=
  ((C.P.B q.1.1).flow (sectionPoint q.1.2) (C.R.time q)).2-q.1.2

theorem cycle_displacement_cont {a b : ℝ} (C : CycleBox a b) :
    Continuous C.displacement := by
  have hc : Continuous (fun q : ℝ×ℝ=>sectionPoint q.2) := by unfold sectionPoint; fun_prop
  exact (return_endpoint_cont C.R C.P _ hc).snd.sub (continuous_snd.comp continuous_subtype_val)

theorem cycle_from_fixed_shooting {a b : ℝ} (C : CycleBox a b) (q : C.R.U)
    (hfix : C.displacement q=0) : cycleExists a b q.1.1 := by
  let B := C.P.B q.1.1
  let z := sectionPoint q.1.2
  let T := C.R.time q
  have hT : 0<T := C.loPos.trans (return_time_mem C.R q).1
  have hhi : T≤C.R.hi := le_of_lt (return_time_mem C.R q).2
  have hy : (B.flow z T).2=q.1.2 := sub_eq_zero.mp hfix
  have hg : heightGap (B.flow z T)=0 := by
    have hh := return_time_zero C.R q
    rwa [C.returnGap] at hh
  have hx : (B.flow z T).1=1+q.1.2 := by unfold heightGap at hg; linarith
  have hreturn : B.flow z T=z := Prod.ext hx hy
  have hp : Function.Periodic (B.flow z) T := fun t=>by
    rw [add_comm,←flow_add,hreturn]
  have htraj (t : ℝ) : 0<(B.flow z t).1 ∧ 0<(B.flow z t).2 ∧
      B.F (B.flow z t)=normalField a b q.1.1 (B.flow z t) := by
    obtain ⟨s,hs,hEq⟩ := hp.exists_mem_Ico hT t 0
    rw [zero_add] at hs
    have hmem : s∈Icc 0 C.R.hi := ⟨hs.1,le_of_lt (hs.2.trans_le hhi)⟩
    have hpos := C.positivePath q q.2 s hmem
    have hf := C.fieldPath q q.2 s hmem
    change 0<(B.flow z s).1 ∧ 0<(B.flow z s).2 at hpos
    change B.F (B.flow z s)=normalField a b q.1.1 (B.flow z s) at hf
    rw [←hEq] at hpos hf
    exact ⟨hpos.1,hpos.2,hf⟩
  have hd (t : ℝ) : HasDerivAt (B.flow z) (normalField a b q.1.1 (B.flow z t)) t := by
    rw [←(htraj t).2.2]
    exact flow_deriv B z t
  let p : PositivePeriodic a b q.1.1 := ⟨fun t=>(B.flow z t).1,fun t=>(B.flow z t).2,T,hT,
    fun t=>congrArg Prod.fst (hp t),fun t=>congrArg Prod.snd (hp t),
    fun t=>(htraj t).1,fun t=>(htraj t).2.1,
    fun t=>(hd t).fst,fun t=>(hd t).snd⟩
  refine ⟨p,?_⟩
  classical
  by_contra! h
  unfold NonconstantPeriodic at h
  push_neg at h
  have hconst (t : ℝ) : B.flow z t=B.flow z 0 := Prod.ext (h t).1 (h t).2
  have h1 := C.R.left q q.2
  have h2 := C.R.right q q.2
  rw [C.returnGap] at h1 h2
  change heightGap (B.flow z C.R.lo)<0 at h1
  change 0<heightGap (B.flow z C.R.hi) at h2
  rw [hconst,hconst] at h1 h2
  linarith

/-- A sign crossing of the Poincare displacement at a given parameter gives
periodic trajectories for every sufficiently close parameter. -/
theorem bracket_implies_parameter_open {a b : ℝ} (C : CycleBox a b)
    (A y1 y2 : ℝ) (hy : y1<y2)
    (hseg : ∀ y∈Icc y1 y2,(A,y)∈C.R.U)
    (hcross : C.displacement ⟨(A,y1),hseg y1 ⟨le_rfl,le_of_lt hy⟩⟩<0 ∧
      0<C.displacement ⟨(A,y2),hseg y2 ⟨le_of_lt hy,le_rfl⟩⟩ ∨
      0<C.displacement ⟨(A,y1),hseg y1 ⟨le_rfl,le_of_lt hy⟩⟩ ∧
      C.displacement ⟨(A,y2),hseg y2 ⟨le_of_lt hy,le_rfl⟩⟩<0) :
    ∃ δ>0,∀ A',|A'-A|<δ→cycleExists a b A' := by
  have hsub : ({A}:Set ℝ) ×ˢ Icc y1 y2 ⊆ C.R.U := by
    rintro ⟨A',y⟩ ⟨hA,hy⟩
    have hh : A'=A := hA
    subst A'
    exact hseg y hy
  obtain ⟨W,V,hWo,hVo,hAW,hIV,hWV⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc C.openU hsub
  have hAin : A∈W := hAW (by simp)
  let mkq := fun (x : W) (y : Icc y1 y2) =>
    (⟨(x.1,y.1),hWV ⟨x.2,hIV y.2⟩⟩ : C.R.U)
  have hmk (y : Icc y1 y2) : Continuous (fun x : W=>mkq x y) := by
    exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hmky (x : W) : Continuous (fun y : Icc y1 y2=>mkq x y) := by
    exact (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  let q0 : W := ⟨A,hAin⟩
  let l : Icc y1 y2 := ⟨y1,le_rfl,le_of_lt hy⟩
  let r : Icc y1 y2 := ⟨y2,le_of_lt hy,le_rfl⟩
  let fL := fun x : W=>C.displacement (mkq x l)
  let fR := fun x : W=>C.displacement (mkq x r)
  have hLc : Continuous fL := (cycle_displacement_cont C).comp (hmk l)
  have hRc : Continuous fR := (cycle_displacement_cont C).comp (hmk r)
  have hcross' : fL q0<0 ∧ 0<fR q0 ∨ 0<fL q0 ∧ fR q0<0 := hcross
  have hev : {x : W | fL x<0 ∧ 0<fR x ∨ 0<fL x ∧ fR x<0}∈𝓝 q0 := by
    rcases hcross' with h|h
    · filter_upwards [hLc.continuousAt (Iio_mem_nhds h.1),hRc.continuousAt (Ioi_mem_nhds h.2)] with x h1 h2
      exact Or.inl ⟨h1,h2⟩
    · filter_upwards [hLc.continuousAt (Ioi_mem_nhds h.1),hRc.continuousAt (Iio_mem_nhds h.2)] with x h1 h2
      exact Or.inr ⟨h1,h2⟩
  obtain ⟨δ1,hδ1,hball1⟩ := Metric.mem_nhds_iff.mp hev
  obtain ⟨δ2,hδ2,hball2⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds hAin)
  refine ⟨min δ1 δ2,lt_min hδ1 hδ2,?_⟩
  intro A' hnear
  have hnear1 : |A'-A|<δ1 := hnear.trans_le (min_le_left _ _)
  have hnear2 : |A'-A|<δ2 := hnear.trans_le (min_le_right _ _)
  have hAW' : A'∈W := hball2 (by simpa [Metric.mem_ball,Real.dist_eq] using hnear2)
  let x : W := ⟨A',hAW'⟩
  have hh := hball1 (show x∈Metric.ball q0 δ1 from by simpa [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,x,q0] using hnear1)
  let F := fun y : Icc y1 y2=>C.displacement (mkq x y)
  have hFc : Continuous F := (cycle_displacement_cont C).comp (hmky x)
  haveI : PreconnectedSpace (Icc y1 y2) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hI : IsPreconnected (univ : Set (Icc y1 y2)) := isPreconnected_univ
  rcases hh with h|h
  · obtain ⟨y,hy,he⟩ := hI.intermediate_value (show l∈univ by simp) (show r∈univ by simp)
      hFc.continuousOn (show 0∈Icc (F l) (F r) from ⟨le_of_lt h.1,le_of_lt h.2⟩)
    exact cycle_from_fixed_shooting C (mkq x y) he
  · obtain ⟨y,hy,he⟩ := hI.intermediate_value (show r∈univ by simp) (show l∈univ by simp)
      hFc.continuousOn (show 0∈Icc (F r) (F l) from ⟨le_of_lt h.2,le_of_lt h.1⟩)
    exact cycle_from_fixed_shooting C (mkq x y) he

#print axioms cycle_from_fixed_shooting
#print axioms bracket_implies_parameter_open
end
end SevenHomoclinic
