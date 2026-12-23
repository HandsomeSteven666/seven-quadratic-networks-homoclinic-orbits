import ParamReturnMultiplier
open Set Filter Metric
open scoped Topology
namespace SevenHomoclinic
noncomputable section

def CycleBox.totalDisp {a b : ℝ} (C : CycleBox a b) (q : ℝ×ℝ) :=
  localDisp C q.1 q.2

theorem totalDisp_contAt {a b : ℝ} (C : CycleBox a b) (q : ℝ×ℝ) (hq : q∈C.R.U) :
    ContinuousAt C.totalDisp q := by
  have hc : ContinuousOn C.totalDisp C.R.U := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun q : C.R.U=>C.totalDisp q)
    have he : (fun q : C.R.U=>C.totalDisp q)=C.displacement := by
      funext q
      exact localDisp_eq C q.1.1 q.1.2 q.2
    rw [he]
    exact cycle_displacement_cont C
  exact (hc q hq).continuousAt (C.openU.mem_nhds hq)

theorem localDisp_cont_y {a b : ℝ} (C : CycleBox a b) (A y : ℝ) (hq : (A,y)∈C.R.U) :
    ContinuousAt (localDisp C A) y :=
  (totalDisp_contAt C (A,y) hq).comp (continuous_const.prodMk continuous_id).continuousAt

theorem localDisp_cont_A {a b : ℝ} (C : CycleBox a b) (A y : ℝ) (hq : (A,y)∈C.R.U) :
    ContinuousAt (fun A=>localDisp C A y) A := by
  have h := (totalDisp_contAt C (A,y) hq).comp (f:=fun B : ℝ=>(B,y)) (continuous_id.prodMk continuous_const).continuousAt
  exact h

theorem signed_zero_derivative (F : ℝ→ℝ) (l r : ℝ)
    (hlr : l<r) (hc : ContinuousOn F (Icc l r))
    (hD : ∀ t∈Ioo l r,F t=0→DifferentiableAt ℝ F t)
    (hl : F l<0) (hr : 0<F r) :
    ∃ t∈Ioo l r,F t=0 ∧ 0≤deriv F t := by
  classical
  let Z := {t∈Icc l r | F t=0}
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc hlr.le hc ⟨hl.le,hr.le⟩
  have hZ : Z.Nonempty := ⟨t,ht,hz⟩
  have hB : BddBelow Z := ⟨l,fun _ h=>h.1.1⟩
  have hC : IsClosed Z := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hmem : sInf Z∈Z := by
    have hh := csInf_mem_closure hZ hB
    rwa [hC.closure_eq] at hh
  let t0 := sInf Z
  have hzero : F t0=0 := hmem.2
  have ht1 : l<t0 := lt_of_le_of_ne hmem.1.1 (by intro he; have hh := hzero; rw [←he] at hh; linarith)
  have ht2 : t0<r := lt_of_le_of_ne hmem.1.2 (by intro he; have hh := hzero; rw [he] at hh; linarith)
  have hneg (s : ℝ) (hs : s∈Ico l t0) : F s<0 := by
    by_contra! h
    obtain ⟨v,hv,hv0⟩ := intermediate_value_Icc hs.1
      (hc.mono (Icc_subset_Icc le_rfl (hs.2.trans ht2).le)) ⟨hl.le,h⟩
    have hZ' : v∈Z := ⟨⟨hv.1,hv.2.trans (hs.2.trans ht2).le⟩,hv0⟩
    exact (not_lt_of_ge (csInf_le hB hZ')) (hv.2.trans_lt hs.2)
  refine ⟨t0,⟨ht1,ht2⟩,hmem.2,?_⟩
  by_contra! h
  have hd := hD t0 ⟨ht1,ht2⟩ hmem.2
  obtain ⟨δ,hδ,hs⟩ := signed_deriv_sides F t0 _ hd.hasDerivAt hmem.2 (ne_of_lt h)
  let d := min (δ/2) ((t0-l)/2)
  have hdpos : 0<d := lt_min (by positivity) (by linarith)
  have hds : d<δ := (min_le_left _ _).trans_lt (by linarith)
  have hh := (hs d hdpos hds).2 h
  have hmem' : t0-d∈Ico l t0 := ⟨by dsimp [d]; linarith [min_le_right (δ/2) ((t0-l)/2)],by linarith⟩
  linarith [hneg _ hmem',hh.1]

theorem signed_zero_derivative_down (F : ℝ→ℝ) (l r : ℝ)
    (hlr : l<r) (hc : ContinuousOn F (Icc l r))
    (hD : ∀ t∈Ioo l r,F t=0→DifferentiableAt ℝ F t)
    (hl : 0<F l) (hr : F r<0) :
    ∃ t∈Ioo l r,F t=0 ∧ deriv F t≤0 := by
  obtain ⟨t,ht,he,h⟩ := signed_zero_derivative (fun t=>-F t) l r hlr hc.neg
    (fun t ht he=>(hD t ht (neg_eq_zero.mp he)).neg) (neg_lt_zero.mpr hl) (neg_pos.mpr hr)
  refine ⟨t,ht,neg_eq_zero.mp he,?_⟩
  rw [(hD t ht (neg_eq_zero.mp he)).hasDerivAt.neg.deriv] at h
  linarith

#print axioms totalDisp_contAt
#print axioms signed_zero_derivative
#print axioms signed_zero_derivative_down
end
end SevenHomoclinic
