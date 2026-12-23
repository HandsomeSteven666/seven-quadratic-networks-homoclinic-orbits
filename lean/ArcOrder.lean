import Turning
import Mathlib.Topology.Order.MonotoneContinuity
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

/-- Two disjoint arch graphs with one coordinate monotone and positive interior:
the arch with lower starting point has strictly higher ending point. -/
theorem nested_arches (L1 U1 L2 U2 m : ℝ) (F G : ℝ→ℝ)
    (hL1 : L1<m) (hL2 : L2<m) (hU1 : m<U1) (hU2 : m<U2)
    (hL : L1<L2) (hF : ContinuousOn F (Icc L1 U1)) (hG : ContinuousOn G (Icc L2 U2))
    (hF0 : F L1=0) (hF1 : F U1=0) (hG0 : G L2=0) (hG1 : G U2=0)
    (hFp : ∀ y∈Ioo L1 U1,0<F y) (hGp : ∀ y∈Ioo L2 U2,0<G y)
    (hdis : ∀ y∈Icc L1 U1, y∈Icc L2 U2 → F y≠G y) : U2<U1 := by
  by_contra! hU
  have hI1 : Icc L2 U1 ⊆ Icc L1 U1 := Icc_subset_Icc (le_of_lt hL) le_rfl
  have hI2 : Icc L2 U1 ⊆ Icc L2 U2 := Icc_subset_Icc le_rfl hU
  have hc : ContinuousOn (fun y=>F y-G y) (Icc L2 U1) :=
    (hF.mono hI1).sub (hG.mono hI2)
  have hp : 0<F L2-G L2 := by
    rw [hG0,sub_zero]
    exact hFp L2 ⟨hL,hL2.trans hU1⟩
  have hn : F U1-G U1≤0 := by
    rw [hF1,zero_sub]
    rcases lt_or_eq_of_le hU with h|h
    · exact neg_nonpos.mpr (le_of_lt (hGp U1 ⟨hL2.trans hU1,h⟩))
    · rw [h,hG1,neg_zero]
  obtain ⟨y,hy,hy0⟩ := intermediate_value_Icc' (le_of_lt (hL2.trans hU1)) hc ⟨hn,le_of_lt hp⟩
  exact hdis y (hI1 hy) (hI2 hy) (sub_eq_zero.mp hy0)

structure AscendingArc (u : ℝ→(ℝ×ℝ)) where
  s : ℝ
  t : ℝ
  st : s<t
  mono : StrictMonoOn (fun q=>(u q).2) (Icc s t)
  cont : Continuous u
  leftZero : heightGap (u s)=0
  rightZero : heightGap (u t)=0
  positive : ∀ q∈Ioo s t,0<heightGap (u q)

def AscendingArc.low {u : ℝ→(ℝ×ℝ)} (C : AscendingArc u) := (u C.s).2
def AscendingArc.high {u : ℝ→(ℝ×ℝ)} (C : AscendingArc u) := (u C.t).2

def AscendingArc.heightIso {u : ℝ→(ℝ×ℝ)} (C : AscendingArc u) :
    Icc C.s C.t ≃o Icc C.low C.high := by
  let F : Icc C.s C.t → Icc C.low C.high := fun q=> ⟨(u q).2,
    ⟨C.mono.monotoneOn ⟨le_rfl,le_of_lt C.st⟩ q.2 q.2.1,
      C.mono.monotoneOn q.2 ⟨le_of_lt C.st,le_rfl⟩ q.2.2⟩⟩
  have hm : StrictMono F := fun p q h=>C.mono p.2 q.2 h
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨q,hq,he⟩ := intermediate_value_Icc (le_of_lt C.st)
      C.cont.snd.continuousOn y.2
    exact ⟨⟨q,hq⟩,Subtype.ext he⟩
  exact hm.orderIsoOfSurjective F hs

def AscendingArc.graph {u : ℝ→(ℝ×ℝ)} (C : AscendingArc u) (y : ℝ) : ℝ :=
  heightGap (u (C.heightIso.symm ⟨max C.low (min C.high y),by
    have h := C.mono ⟨le_rfl,le_of_lt C.st⟩ ⟨le_of_lt C.st,le_rfl⟩ C.st
    exact ⟨le_max_left _ _,max_le (le_of_lt h) (min_le_left _ _)⟩⟩))

theorem graph_cont {u : ℝ→(ℝ×ℝ)} (C : AscendingArc u) : Continuous C.graph := by
  have hcl : Continuous (fun y : ℝ=>max C.low (min C.high y)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hsub : Continuous (fun y : ℝ=>(⟨max C.low (min C.high y),by
    have h := C.mono ⟨le_rfl,le_of_lt C.st⟩ ⟨le_of_lt C.st,le_rfl⟩ C.st
    exact ⟨le_max_left _ _,max_le (le_of_lt h) (min_le_left _ _)⟩⟩ : Icc C.low C.high)) :=
      hcl.subtype_mk _
  have h := C.cont.comp (continuous_subtype_val.comp (C.heightIso.symm.continuous.comp hsub))
  unfold AscendingArc.graph heightGap
  exact (h.fst.sub h.snd).sub continuous_const

theorem graph_value {u : ℝ→(ℝ×ℝ)} (C : AscendingArc u) (y : ℝ) (hy : y∈Icc C.low C.high) :
    ∃ q∈Icc C.s C.t,(u q).2=y ∧ heightGap (u q)=C.graph y := by
  let yy : Icc C.low C.high := ⟨y,hy⟩
  let q := C.heightIso.symm yy
  have h := congrArg Subtype.val (C.heightIso.apply_symm_apply yy)
  change (u q).2=y at h
  refine ⟨q,q.2,h,?_⟩
  unfold AscendingArc.graph
  have he : (⟨max C.low (min C.high y),by
    have hh := C.mono ⟨le_rfl,le_of_lt C.st⟩ ⟨le_of_lt C.st,le_rfl⟩ C.st
    exact ⟨le_max_left _ _,max_le (le_of_lt hh) (min_le_left _ _)⟩⟩ : Icc C.low C.high)=yy := by
    apply Subtype.ext
    change max C.low (min C.high y)=y
    rw [min_eq_right hy.2,max_eq_right hy.1]
  rw [he]

theorem graph_endpoint_values {u : ℝ→(ℝ×ℝ)} (C : AscendingArc u) :
    C.graph C.low=0 ∧ C.graph C.high=0 := by
  have hLH : C.low<C.high := C.mono ⟨le_rfl,le_of_lt C.st⟩ ⟨le_of_lt C.st,le_rfl⟩ C.st
  obtain ⟨q,hq,hy,hg⟩ := graph_value C C.low ⟨le_rfl,le_of_lt hLH⟩
  have he : q=C.s := C.mono.injOn hq ⟨le_rfl,le_of_lt C.st⟩ hy
  obtain ⟨r,hr,hy',hg'⟩ := graph_value C C.high ⟨le_of_lt hLH,le_rfl⟩
  have he' : r=C.t := C.mono.injOn hr ⟨le_of_lt C.st,le_rfl⟩ hy'
  rw [he] at hg
  rw [he'] at hg'
  exact ⟨hg.symm.trans C.leftZero,hg'.symm.trans C.rightZero⟩

theorem graph_positive {u : ℝ→(ℝ×ℝ)} (C : AscendingArc u) (y : ℝ) (hy : y∈Ioo C.low C.high) :
    0<C.graph y := by
  obtain ⟨q,hq,hY,hG⟩ := graph_value C y (Ioo_subset_Icc_self hy)
  have hs : q≠C.s := fun he=>by rw [he] at hY; exact (ne_of_lt hy.1) hY
  have ht : q≠C.t := fun he=>by rw [he] at hY; exact (ne_of_gt hy.2) hY
  rw [←hG]
  exact C.positive q ⟨lt_of_le_of_ne hq.1 hs.symm,lt_of_le_of_ne hq.2 ht⟩

theorem ascending_graph_nonintersect {u : ℝ→(ℝ×ℝ)} (C D : AscendingArc u)
    (hinj : Function.Injective u) (hsep : C.t<D.s) (y : ℝ)
    (hyC : y∈Icc C.low C.high) (hyD : y∈Icc D.low D.high) : C.graph y≠D.graph y := by
  intro he
  obtain ⟨q,hq,hY,hG⟩ := graph_value C y hyC
  obtain ⟨r,hr,hY',hG'⟩ := graph_value D y hyD
  have h2 : (u q).2=(u r).2 := hY.trans hY'.symm
  have hGap : heightGap (u q)=heightGap (u r) := hG.trans (he.trans hG'.symm)
  have h1 : (u q).1=(u r).1 := by unfold heightGap at hGap; linarith
  have hqr := hinj (Prod.ext h1 h2)
  linarith [hq.2,hr.1]

theorem ascending_arc_nesting {u : ℝ→(ℝ×ℝ)} (C D : AscendingArc u) (hinj : Function.Injective u)
    (hsep : C.t<D.s) (m : ℝ) (hC : C.low<m ∧ m<C.high) (hD : D.low<m ∧ m<D.high)
    (hL : C.low<D.low) : D.high<C.high := by
  exact nested_arches C.low C.high D.low D.high m C.graph D.graph hC.1 hD.1 hC.2 hD.2
    hL (graph_cont C).continuousOn (graph_cont D).continuousOn
    (graph_endpoint_values C).1 (graph_endpoint_values C).2
    (graph_endpoint_values D).1 (graph_endpoint_values D).2
    (graph_positive C) (graph_positive D) (ascending_graph_nonintersect C D hinj hsep)

#print axioms nested_arches
#print axioms graph_cont
#print axioms ascending_arc_nesting
end
end SevenHomoclinic
