import ParamFlow
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

structure ReturnBox where
  U : Set (ℝ×ℝ)
  lo : ℝ
  hi : ℝ
  order : lo<hi
  F : (ℝ×ℝ)→ℝ→ℝ
  cont : Continuous (fun p : (ℝ×ℝ)×ℝ=>F p.1 p.2)
  left : ∀ q∈U,F q lo<0
  right : ∀ q∈U,0<F q hi
  mono : ∀ q∈U,StrictMonoOn (F q) (Icc lo hi)

theorem return_exists (R : ReturnBox) (q : R.U) :
    ∃ t∈Ioo R.lo R.hi,R.F q t=0 := by
  have hc : Continuous (R.F q) := R.cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨t,ht,hzero⟩ := intermediate_value_Icc (le_of_lt R.order) hc.continuousOn
    ⟨le_of_lt (R.left q q.2),le_of_lt (R.right q q.2)⟩
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,hzero⟩
  · intro he
    rw [←he] at hzero
    linarith [R.left q q.2]
  · intro he
    rw [he] at hzero
    linarith [R.right q q.2]

def ReturnBox.time (R : ReturnBox) (q : R.U) : ℝ := Classical.choose (return_exists R q)

theorem return_time_mem (R : ReturnBox) (q : R.U) : R.time q∈Ioo R.lo R.hi :=
  (Classical.choose_spec (return_exists R q)).1

theorem return_time_zero (R : ReturnBox) (q : R.U) : R.F q (R.time q)=0 :=
  (Classical.choose_spec (return_exists R q)).2

theorem return_time_cont (R : ReturnBox) : Continuous R.time := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let b := (max a R.lo+R.time q)/2
    have hqr := return_time_mem R q
    have hb1 : a<b := by dsimp [b]; linarith [le_max_left a R.lo, max_lt ha hqr.1]
    have hb2 : R.lo<b := by dsimp [b]; linarith [le_max_right a R.lo,max_lt ha hqr.1]
    have hb3 : b<R.time q := by dsimp [b]; linarith [max_lt ha hqr.1]
    have hbmem : b∈Icc R.lo R.hi := ⟨le_of_lt hb2,le_of_lt (hb3.trans hqr.2)⟩
    have hneg : R.F q b<0 := by
      have hh := R.mono q q.2 hbmem (Ioo_subset_Icc_self hqr) hb3
      rwa [return_time_zero] at hh
    have hcont : Continuous (fun p : R.U=>R.F p b) :=
      R.cont.comp (continuous_subtype_val.prodMk continuous_const)
    filter_upwards [hcont.continuousAt (Iio_mem_nhds hneg)] with p hp
    apply hb1.trans
    by_contra! h
    have hh := (R.mono p p.2).monotoneOn (Ioo_subset_Icc_self (return_time_mem R p)) hbmem h
    rw [return_time_zero] at hh
    exact (not_lt_of_ge hh) hp
  · intro a ha
    let b := (R.time q+min a R.hi)/2
    have hqr := return_time_mem R q
    have hb1 : b<a := by dsimp [b]; linarith [min_le_left a R.hi,lt_min ha hqr.2]
    have hb2 : b<R.hi := by dsimp [b]; linarith [min_le_right a R.hi,lt_min ha hqr.2]
    have hb3 : R.time q<b := by dsimp [b]; linarith [lt_min ha hqr.2]
    have hbmem : b∈Icc R.lo R.hi := ⟨le_of_lt (hqr.1.trans hb3),le_of_lt hb2⟩
    have hpos : 0<R.F q b := by
      have hh := R.mono q q.2 (Ioo_subset_Icc_self hqr) hbmem hb3
      rwa [return_time_zero] at hh
    have hcont : Continuous (fun p : R.U=>R.F p b) :=
      R.cont.comp (continuous_subtype_val.prodMk continuous_const)
    filter_upwards [hcont.continuousAt (Ioi_mem_nhds hpos)] with p hp
    apply lt_trans ?_ hb1
    by_contra! h
    have hh := (R.mono p p.2).monotoneOn hbmem (Ioo_subset_Icc_self (return_time_mem R p)) h
    rw [return_time_zero] at hh
    exact (not_lt_of_ge hh) hp

/-- Given a continuous flow-family near a transverse return window, its exact
return endpoint is continuous in parameter and section coordinate. -/
theorem return_endpoint_cont (R : ReturnBox) (P : ParamFamily) (initial : ℝ×ℝ→(ℝ×ℝ))
    (hi : Continuous initial) :
    Continuous (fun p : R.U => (P.B p.1.1).flow (initial p) (R.time p)) := by
  have hc := param_flow_continuous P
  exact hc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
    ((hi.comp continuous_subtype_val).prodMk (return_time_cont R)))

#print axioms return_exists
#print axioms return_time_cont
#print axioms return_endpoint_cont
end
end SevenHomoclinic
