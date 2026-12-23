import LocalCycleBox
import SaddleTerminationFull
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

def localDisp {a b : ℝ} (C : CycleBox a b) (A y : ℝ) : ℝ := by
  classical
  exact if h : (A,y)∈C.R.U then C.displacement ⟨(A,y),h⟩ else 0

theorem localDisp_eq {a b : ℝ} (C : CycleBox a b) (A y : ℝ) (h : (A,y)∈C.R.U) :
    localDisp C A y=C.displacement ⟨(A,y),h⟩ := by
  unfold localDisp
  rw [dif_pos h]

theorem derivative_bracket_persistence {a b : ℝ} (C : CycleBox a b) (A y : ℝ)
    (hq : (A,y)∈C.R.U) (hfix : C.displacement ⟨(A,y),hq⟩=0)
    (d : ℝ) (hd : HasDerivAt (localDisp C A) d y) (hdn : d≠0) :
    ∃ δ>0,∀ A',|A'-A|<δ→cycleExists a b A' := by
  have h0 : localDisp C A y=0 := (localDisp_eq C A y hq).trans hfix
  obtain ⟨ρ,hρ,hside⟩ := signed_deriv_sides _ y d hd h0 hdn
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp (C.openU.mem_nhds hq)
  let e := min (ρ/2) (η/2)
  have hep : 0<e := lt_min (by positivity) (by positivity)
  have heρ : e<ρ := (min_le_left _ _).trans_lt (by linarith)
  have heη : e<η := (min_le_right _ _).trans_lt (by linarith)
  have hI (s : ℝ) (hs : s∈Icc (y-e) (y+e)) : (A,s)∈C.R.U := by
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,max_lt_iff]
    exact ⟨hη,lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩) heη⟩
  have hh := hside e hep heρ
  have hL : (A,y-e)∈C.R.U := hI _ ⟨le_rfl,by linarith⟩
  have hR : (A,y+e)∈C.R.U := hI _ ⟨by linarith,le_rfl⟩
  apply bracket_implies_parameter_open C A (y-e) (y+e) (by linarith) hI
  rcases lt_or_gt_of_ne hdn with h|h
  · right
    simpa only [localDisp_eq C A _ hL,localDisp_eq C A _ hR] using hh.2 h
  · left
    simpa only [localDisp_eq C A _ hL,localDisp_eq C A _ hR] using hh.1 h

def CycleReturnNondegenerate (a b : ℝ) : Prop :=
  ∀ A,hopfValue a b<A → cycleExists a b A →
    ∃ C : CycleBox a b, ∃ y : ℝ, ∃ hq : (A,y)∈C.R.U,
      C.displacement ⟨(A,y),hq⟩=0 ∧ ∃ d≠0,HasDerivAt (localDisp C A) d y

theorem cycle_persistence_of_nondegenerate_return (a b : ℝ)
    (h : CycleReturnNondegenerate a b) : CyclePersistence a b := by
  intro A hA hc
  obtain ⟨C,y,hq,hfix,d,hdn,hd⟩ := h A hA hc
  exact derivative_bracket_persistence C A y hq hfix d hd hdn

theorem normalized_existence_of_nondegenerate_return
    (h : ∀ a b, 1<a → a<b → CycleReturnNondegenerate a b) : NormalizedExistence :=
  normalized_existence_of_persistence
    (fun a b ha hb=>cycle_persistence_of_nondegenerate_return a b (h a b ha hb))

#print axioms derivative_bracket_persistence
#print axioms cycle_persistence_of_nondegenerate_return
#print axioms normalized_existence_of_nondegenerate_return
end
end SevenHomoclinic
