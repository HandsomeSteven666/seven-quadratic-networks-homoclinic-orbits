import LocalFold
open Set Filter Metric
open scoped Topology
namespace SevenHomoclinic
noncomputable section

/-- The planar comparison interface, discharged in SevenClosure: for two distinct local return
fixed points ordered by their minimum-height section, the outer derivative
cannot be nonnegative while the inner derivative is nonpositive. -/
def NoBadPair (a b : ℝ) : Prop :=
  ∀ (C : CycleBox a b) (A l r : ℝ),hopfValue a b<A → l<r → r<Sy b →
    ∀ (hl : (A,l)∈C.R.U) (hr : (A,r)∈C.R.U),
    C.displacement ⟨(A,l),hl⟩=0 → C.displacement ⟨(A,r),hr⟩=0 →
    ¬ (0≤deriv (localDisp C A) l ∧ deriv (localDisp C A) r≤0)

def RightCyclePersistence (a b : ℝ) : Prop :=
  ∀ A,hopfValue a b<A → cycleExists a b A →
    ∃ δ>0,∀ B,A≤B→B<A+δ→cycleExists a b B

theorem root_of_opposite_signs {a b : ℝ} (C : CycleBox a b) (A l r : ℝ)
    (hlr : l≤r) (hI : ∀ z∈Icc l r,(A,z)∈C.R.U)
    (hsgn : (localDisp C A l≤0 ∧ 0≤localDisp C A r) ∨
      (localDisp C A r≤0 ∧ 0≤localDisp C A l)) :
    cycleExists a b A := by
  have hc : ContinuousOn (localDisp C A) (Icc l r) := fun z hz=>
    (localDisp_cont_y C A z (hI z hz)).continuousWithinAt
  obtain ⟨z,hz,he⟩ : ∃ z∈Icc l r,localDisp C A z=0 := by
    rcases hsgn with h|h
    · exact intermediate_value_Icc hlr hc h
    · exact intermediate_value_Icc' hlr hc h
  rw [localDisp_eq C A z (hI z hz)] at he
  exact cycle_from_fixed_shooting C ⟨(A,z),hI z hz⟩ he

theorem right_persistence_of_no_bad_pair (a b : ℝ) (ha : 1<a) (hb : a<b) (hbad : NoBadPair a b) :
    RightCyclePersistence a b := by
  intro A hA hc
  have hApos := (one_div_pos.mpr (sub_pos.mpr hb)).trans hA
  obtain ⟨p,hp⟩ := hc
  obtain ⟨C,y,hq,hy,_,hfix⟩ := local_cycle_box_exists_below a b A ha hb hApos p hp
  let S : ReturnSetup a b := ⟨C,A,y,hq,hfix,hApos,hy,ha,hb⟩
  let d := Real.exp (traceInt S.traceFun S.T)-1
  have hd : HasDerivAt (localDisp C A) d y := setup_return_multiplier a b S
  by_cases hdn : d≠0
  · obtain ⟨δ,hδ,hclose⟩ := derivative_bracket_persistence C A y hq hfix d hd hdn
    exact ⟨δ,hδ,fun B hB hB' =>hclose B (by rw [abs_of_nonneg (sub_nonneg.mpr hB)]; linarith)⟩
  have hd0 : d=0 := not_ne_iff.mp hdn
  have hneutral : traceInt S.traceFun S.T=0 := by
    apply Real.exp_injective
    rw [Real.exp_zero]
    unfold d at hd0
    linarith
  obtain ⟨dA,hdAneg,hdA⟩ := neutral_parameter_multiplier_negative S hneutral
  have h0 : localDisp C A y=0 := (localDisp_eq C A y hq).trans hfix
  obtain ⟨δ0,hδ0,hs⟩ := signed_deriv_sides (fun B=>localDisp C B y) A dA hdA h0 (ne_of_lt hdAneg)
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp (C.openU.mem_nhds hq)
  let r := min (η/4) ((Sy b-y)/4)
  let δ := min (η/4) ((A-hopfValue a b)/4)
  have hr : 0<r := lt_min (by positivity) (by linarith)
  have hδ : 0<δ := lt_min (by positivity) (by linarith)
  have hrη : r<η := (min_le_left _ _).trans_lt (by linarith)
  have hδη : δ<η := (min_le_left _ _).trans_lt (by linarith)
  have hBhopf (B : ℝ) (hB : |B-A|<δ) : hopfValue a b<B := by
    have hδA := min_le_right (η/4) ((A-hopfValue a b)/4)
    rw [abs_lt] at hB
    linarith [hB.1]
  have hzbelow (z : ℝ) (hz : z∈Icc (y-r) (y+r)) : z<Sy b := by
    have h := min_le_right (η/4) ((Sy b-y)/4)
    linarith [hz.2]
  have hrect (B : ℝ) (hB : |B-A|<δ) (z : ℝ) (hz : z∈Icc (y-r) (y+r)) : (B,z)∈C.R.U := by
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
    exact ⟨hB.trans hδη,(abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩).trans_lt hrη⟩
  have hAδ : |A-A|<δ := by simpa using hδ
  have hDiff (B : ℝ) (hB : |B-A|<δ) (z : ℝ) (hz : z∈Icc (y-r) (y+r)) (he : localDisp C B z=0) :
      DifferentiableAt ℝ (localDisp C B) z := by
    let S' : ReturnSetup a b := ⟨C,B,z,hrect B hB z hz,
      (localDisp_eq C B z (hrect B hB z hz)).symm.trans he,
      (one_div_pos.mpr (sub_pos.mpr hb)).trans (hBhopf B hB),hzbelow z hz,ha,hb⟩
    exact (setup_return_multiplier a b S').differentiableAt
  by_cases hpos : ∃ z∈Icc (y-r) (y+r),0<localDisp C A z
  · obtain ⟨z,hz,hzpos⟩ := hpos
    obtain ⟨ρ,hρ,hρb⟩ := Metric.mem_nhds_iff.mp ((localDisp_cont_A C A z (hrect A hAδ z hz)) (Ioi_mem_nhds hzpos))
    let Δ := min δ0 (min δ ρ)
    have hΔ : 0<Δ := lt_min hδ0 (lt_min hδ hρ)
    refine ⟨Δ,hΔ,?_⟩
    intro B hB hB'
    rcases lt_or_eq_of_le hB with hlt|he
    · have hh : 0<B-A := sub_pos.mpr hlt
      have hδ' : B-A<δ := (show B-A<Δ by linarith).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hρ' : B-A<ρ := (show B-A<Δ by linarith).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hδ0' : B-A<δ0 := (show B-A<Δ by linarith).trans_le (min_le_left _ _)
      have hBabs : |B-A|<δ := by rw [abs_of_pos hh]; exact hδ'
      have hcenter := (hs (B-A) hh hδ0').2 hdAneg |>.2
      rw [show A+(B-A)=B by ring] at hcenter
      have hz' := hρb (show B∈Metric.ball A ρ from by rw [Metric.mem_ball,Real.dist_eq,abs_of_pos hh]; exact hρ')
      rcases le_total z y with h|h
      · apply root_of_opposite_signs C B z y h
          (fun w hw=>hrect B hBabs w ⟨hz.1.trans hw.1,hw.2.trans (by linarith)⟩)
        exact Or.inr ⟨hcenter.le,hz'.le⟩
      · apply root_of_opposite_signs C B y z h
          (fun w hw=>hrect B hBabs w ⟨(by linarith : y-r≤y).trans hw.1,hw.2.trans hz.2⟩)
        exact Or.inl ⟨hcenter.le,hz'.le⟩
    · exact he ▸ (show cycleExists a b A from ⟨p,hp⟩)
  push_neg at hpos
  have hzeroInterval (l u : ℝ) (hlu : l<u) (hI : Ioo l u⊆Icc (y-r) (y+r))
      (hz : ∀ z∈Ioo l u,localDisp C A z=0) : False := by
    let l' := l+(u-l)/3
    let r' := l+2*(u-l)/3
    have hl' : l'∈Ioo l u := by unfold l'; constructor <;> linarith
    have hr' : r'∈Ioo l u := by unfold r'; constructor <;> linarith
    have hder0 (z : ℝ) (hzm : z∈Ioo l u) : deriv (localDisp C A) z=0 := by
      have hd := hDiff A hAδ z (hI hzm) (hz z hzm)
      have hdc : HasDerivAt (localDisp C A) 0 z := by
        apply (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq
        filter_upwards [isOpen_Ioo.mem_nhds hzm] with t ht
        exact hz t ht
      exact hdc.deriv
    have hlm := hrect A hAδ l' (hI hl')
    have hrm := hrect A hAδ r' (hI hr')
    have hlf := (localDisp_eq C A l' hlm).symm.trans (hz l' hl')
    have hrf := (localDisp_eq C A r' hrm).symm.trans (hz r' hr')
    exact hbad C A l' r' hA (by unfold l' r'; linarith) (hzbelow r' (hI hr')) hlm hrm hlf hrf
      ⟨by rw [hder0 l' hl'],by rw [hder0 r' hr']⟩
  by_cases hleft : ∃ z∈Ioo (y-r) y,localDisp C A z<0
  · by_cases hright : ∃ z∈Ioo y (y+r),localDisp C A z<0
    · exfalso
      obtain ⟨l,hl,hlneg⟩ := hleft
      obtain ⟨u,hu,huneg⟩ := hright
      have hlI : l∈Icc (y-r) (y+r) := ⟨hl.1.le,by linarith [hl.2]⟩
      have huI : u∈Icc (y-r) (y+r) := ⟨by linarith [hu.1],hu.2.le⟩
      obtain ⟨ρl,hρl,hρlb⟩ := Metric.mem_nhds_iff.mp ((localDisp_cont_A C A l (hrect A hAδ l hlI)) (Iio_mem_nhds hlneg))
      obtain ⟨ρu,hρu,hρub⟩ := Metric.mem_nhds_iff.mp ((localDisp_cont_A C A u (hrect A hAδ u huI)) (Iio_mem_nhds huneg))
      let e := min δ0 (min δ (min ρl ρu))/2
      have hep : 0<e := by unfold e; positivity
      have he0 : e<δ0 := by unfold e; linarith [min_le_left δ0 (min δ (min ρl ρu))]
      have heδ : e<δ := by unfold e; linarith [(min_le_right δ0 (min δ (min ρl ρu))).trans (min_le_left δ (min ρl ρu))]
      have hel : e<ρl := by unfold e; linarith [(min_le_right δ0 (min δ (min ρl ρu))).trans ((min_le_right δ (min ρl ρu)).trans (min_le_left ρl ρu))]
      have heu : e<ρu := by unfold e; linarith [(min_le_right δ0 (min δ (min ρl ρu))).trans ((min_le_right δ (min ρl ρu)).trans (min_le_right ρl ρu))]
      let B := A-e
      have hBabs : |B-A|<δ := by unfold B; rw [show A-e-A= -e by ring,abs_neg,abs_of_pos hep]; exact heδ
      have hBball (ρ : ℝ) (hρ : e<ρ) : B∈Metric.ball A ρ := by
        rw [Metric.mem_ball,Real.dist_eq]
        unfold B
        rw [show A-e-A= -e by ring,abs_neg,abs_of_pos hep]
        exact hρ
      have hl' : localDisp C B l<0 := hρlb (hBball ρl hel)
      have hu' : localDisp C B u<0 := hρub (hBball ρu heu)
      have hy' : 0<localDisp C B y := (hs e hep he0).2 hdAneg |>.1
      have hI1 : Icc l y⊆Icc (y-r) (y+r) := Icc_subset_Icc hlI.1 (by linarith)
      have hI2 : Icc y u⊆Icc (y-r) (y+r) := Icc_subset_Icc (by linarith) huI.2
      obtain ⟨v,hv,hv0,hvd⟩ := signed_zero_derivative (localDisp C B) l y hl.2
        (fun z hz=>(localDisp_cont_y C B z (hrect B hBabs z (hI1 hz))).continuousWithinAt)
        (fun z hz he=>hDiff B hBabs z (hI1 (Ioo_subset_Icc_self hz)) he) hl' hy'
      obtain ⟨w,hw,hw0,hwd⟩ := signed_zero_derivative_down (localDisp C B) y u hu.1
        (fun z hz=>(localDisp_cont_y C B z (hrect B hBabs z (hI2 hz))).continuousWithinAt)
        (fun z hz he=>hDiff B hBabs z (hI2 (Ioo_subset_Icc_self hz)) he) hy' hu'
      have hvm := hrect B hBabs v (hI1 (Ioo_subset_Icc_self hv))
      have hwm := hrect B hBabs w (hI2 (Ioo_subset_Icc_self hw))
      exact hbad C B v w (hBhopf B hBabs) (hv.2.trans hw.1) (hzbelow w (hI2 (Ioo_subset_Icc_self hw)))
        hvm hwm ((localDisp_eq C B v hvm).symm.trans hv0) ((localDisp_eq C B w hwm).symm.trans hw0) ⟨hvd,hwd⟩
    · exfalso
      push_neg at hright
      apply hzeroInterval y (y+r) (by linarith) (fun z hz=>⟨by linarith [hz.1],hz.2.le⟩)
      intro z hz
      exact le_antisymm (hpos z ⟨by linarith [hz.1],hz.2.le⟩) (hright z hz)
  · exfalso
    push_neg at hleft
    apply hzeroInterval (y-r) y (by linarith) (fun z hz=>⟨hz.1.le,by linarith [hz.2]⟩)
    intro z hz
    exact le_antisymm (hpos z ⟨hz.1.le,by linarith [hz.2]⟩) (hleft z hz)

#print axioms right_persistence_of_no_bad_pair
end
end SevenHomoclinic
