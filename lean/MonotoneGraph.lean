import PlanarCycleArches
open Set Filter
namespace SevenHomoclinic
noncomputable section

structure IncreasingGraph (x y : ℝ→ℝ) where
  s : ℝ
  t : ℝ
  st : s<t
  mono : StrictMonoOn x (Icc s t)
  contX : Continuous x
  contY : Continuous y

def IncreasingGraph.low {x y : ℝ→ℝ} (G : IncreasingGraph x y) := x G.s
def IncreasingGraph.high {x y : ℝ→ℝ} (G : IncreasingGraph x y) := x G.t

theorem IncreasingGraph.low_lt_high {x y : ℝ→ℝ} (G : IncreasingGraph x y) : G.low<G.high :=
  G.mono ⟨le_rfl,G.st.le⟩ ⟨G.st.le,le_rfl⟩ G.st

def IncreasingGraph.iso {x y : ℝ→ℝ} (G : IncreasingGraph x y) :
    Icc G.s G.t ≃o Icc G.low G.high := by
  let f : Icc G.s G.t → Icc G.low G.high := fun r=>⟨x r,
    ⟨G.mono.monotoneOn ⟨le_rfl,G.st.le⟩ r.2 r.2.1,
      G.mono.monotoneOn r.2 ⟨G.st.le,le_rfl⟩ r.2.2⟩⟩
  have hmono : StrictMono f := fun p q h=>G.mono p.2 q.2 h
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc G.st.le G.contX.continuousOn z.2
    exact ⟨⟨r,hr⟩,Subtype.ext he⟩
  exact hmono.orderIsoOfSurjective f hsurj

def IncreasingGraph.atTime {x y : ℝ→ℝ} (G : IncreasingGraph x y) (z : ℝ) : ℝ :=
  G.iso.symm ⟨max G.low (min G.high z),⟨le_max_left _ _,max_le G.low_lt_high.le (min_le_left _ _)⟩⟩

def IncreasingGraph.graph {x y : ℝ→ℝ} (G : IncreasingGraph x y) (z : ℝ) : ℝ := y (G.atTime z)

theorem IncreasingGraph.time_cont {x y : ℝ→ℝ} (G : IncreasingGraph x y) : Continuous G.atTime := by
  have hc : Continuous (fun z : ℝ=>max G.low (min G.high z)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hs : Continuous (fun z : ℝ=>(⟨max G.low (min G.high z),⟨le_max_left _ _,max_le G.low_lt_high.le (min_le_left _ _)⟩⟩ : Icc G.low G.high)) :=
    hc.subtype_mk _
  exact continuous_subtype_val.comp (G.iso.symm.continuous.comp hs)

theorem IncreasingGraph.graph_cont {x y : ℝ→ℝ} (G : IncreasingGraph x y) : Continuous G.graph :=
  G.contY.comp G.time_cont

theorem IncreasingGraph.time_mem {x y : ℝ→ℝ} (G : IncreasingGraph x y) (z : ℝ) :
    G.atTime z∈Icc G.s G.t :=
  (G.iso.symm ⟨max G.low (min G.high z),⟨le_max_left _ _,max_le G.low_lt_high.le (min_le_left _ _)⟩⟩).2

theorem IncreasingGraph.time_value {x y : ℝ→ℝ} (G : IncreasingGraph x y) (z : ℝ)
    (hz : z∈Icc G.low G.high) : x (G.atTime z)=z := by
  let zz : Icc G.low G.high := ⟨z,hz⟩
  have he : (⟨max G.low (min G.high z),⟨le_max_left _ _,max_le G.low_lt_high.le (min_le_left _ _)⟩⟩ : Icc G.low G.high)=zz := by
    apply Subtype.ext
    dsimp [zz]
    rw [min_eq_right hz.2,max_eq_right hz.1]
  unfold IncreasingGraph.atTime
  rw [he]
  exact congrArg Subtype.val (G.iso.apply_symm_apply zz)

theorem IncreasingGraph.time_inverse {x y : ℝ→ℝ} (G : IncreasingGraph x y) (r : ℝ)
    (hr : r∈Icc G.s G.t) : G.atTime (x r)=r := by
  apply G.mono.injOn (G.time_mem _) hr
  exact G.time_value _ ⟨G.mono.monotoneOn ⟨le_rfl,G.st.le⟩ hr hr.1,
    G.mono.monotoneOn hr ⟨G.st.le,le_rfl⟩ hr.2⟩

theorem IncreasingGraph.graph_at {x y : ℝ→ℝ} (G : IncreasingGraph x y) (r : ℝ)
    (hr : r∈Icc G.s G.t) : G.graph (x r)=y r := by
  unfold IncreasingGraph.graph
  rw [G.time_inverse r hr]

theorem IncreasingGraph.time_strict_inside {x y : ℝ→ℝ} (G : IncreasingGraph x y) (z : ℝ)
    (hz : z∈Ioo G.low G.high) : G.atTime z∈Ioo G.s G.t := by
  have h := G.time_mem z
  have hx := G.time_value z (Ioo_subset_Icc_self hz)
  exact ⟨lt_of_le_of_ne h.1 (by intro he; rw [←he] at hx; exact (ne_of_lt hz.1) hx),
    lt_of_le_of_ne h.2 (by intro he; rw [he] at hx; exact (ne_of_gt hz.2) hx)⟩

theorem graph_order_strict (f g : ℝ→ℝ) (l r c : ℝ)
    (hc : c∈Icc l r) (hf : ContinuousOn f (Icc l r)) (hg : ContinuousOn g (Icc l r))
    (hdis : ∀ z∈Icc l r,f z≠g z) (hcmp : g c<f c) :
    ∀ z∈Icc l r,g z<f z := by
  intro z hz
  by_contra! h
  have hd := hf.sub hg
  rcases le_total c z with hcz|hzc
  · obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hcz (hd.mono (Icc_subset_Icc hc.1 hz.2))
      ⟨sub_nonpos.mpr h,sub_nonneg.mpr hcmp.le⟩
    exact hdis v ⟨hc.1.trans hv.1,hv.2.trans hz.2⟩ (sub_eq_zero.mp he)
  · obtain ⟨v,hv,he⟩ := intermediate_value_Icc hzc (hd.mono (Icc_subset_Icc hz.1 hc.2))
      ⟨sub_nonpos.mpr h,sub_nonneg.mpr hcmp.le⟩
    exact hdis v ⟨hz.1.trans hv.1,hv.2.trans hc.2⟩ (sub_eq_zero.mp he)

#print axioms IncreasingGraph.time_value
#print axioms IncreasingGraph.time_inverse
#print axioms graph_order_strict
end
end SevenHomoclinic
