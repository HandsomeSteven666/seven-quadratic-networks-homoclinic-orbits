import CycleSection
import GraphGeometry
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem log_coordinate_X_eq {a b A : ℝ} (p q : PositivePeriodic a b A)
    (ha : 1<a) (hb : a<b) (s t : ℝ) (h : cycleLogY p s=cycleLogY q t) : p.X s=q.X t := by
  obtain ⟨hq,_,_,_,hC,_,_,_⟩ := proj_parameters a b ha hb
  unfold cycleLogY projLogY at h
  have hp : 0<2*projQ a b/(projC a b*p.X s) :=
    div_pos (mul_pos (by norm_num) hq) (mul_pos hC (p.positiveX s))
  have hq' : 0<2*projQ a b/(projC a b*q.X t) :=
    div_pos (mul_pos (by norm_num) hq) (mul_pos hC (q.positiveX t))
  have he := congrArg Real.exp h
  rw [Real.exp_log hp,Real.exp_log hq'] at he
  field_simp [ne_of_gt hC,ne_of_gt (p.positiveX s),ne_of_gt (q.positiveX t)] at he
  nlinarith [mul_pos hq hC]

theorem log_coordinate_X_reverse {a b A : ℝ} (p q : PositivePeriodic a b A)
    (ha : 1<a) (hb : a<b) (s t : ℝ) (h : cycleLogY q t<cycleLogY p s) : p.X s<q.X t := by
  obtain ⟨hq,_,_,_,hC,_,_,_⟩ := proj_parameters a b ha hb
  unfold cycleLogY projLogY at h
  have hp : 0<2*projQ a b/(projC a b*p.X s) :=
    div_pos (mul_pos (by norm_num) hq) (mul_pos hC (p.positiveX s))
  have hq' : 0<2*projQ a b/(projC a b*q.X t) :=
    div_pos (mul_pos (by norm_num) hq) (mul_pos hC (q.positiveX t))
  have he := Real.exp_lt_exp.mpr h
  rw [Real.exp_log hp,Real.exp_log hq'] at he
  have hh := (div_lt_div_iff₀ (mul_pos hC (q.positiveX t)) (mul_pos hC (p.positiveX s))).mp he
  exact lt_of_mul_lt_mul_left (by nlinarith only [hh] : (2*projQ a b*projC a b)*p.X s<
    (2*projQ a b*projC a b)*q.X t) (by positivity)

theorem xi_same_X_reverse {a b A : ℝ} (p q : PositivePeriodic a b A)
    (ha : 1<a) (hb : a<b) (s t : ℝ) (hX : p.X s=q.X t)
    (hξ : cycleXi q t<cycleXi p s) : p.Y s<q.Y t := by
  obtain ⟨hq,he,_,_,_,_,_,_⟩ := proj_parameters a b ha hb
  unfold cycleXi projXi at hξ
  rw [hX] at hξ
  have h := (div_lt_div_iff_of_pos_right he).mp hξ
  have hh : 2*projQ a b*p.Y s/q.X t<2*projQ a b*q.Y t/q.X t := by linarith
  have hh' := (div_lt_div_iff_of_pos_right (q.positiveX t)).mp hh
  exact lt_of_mul_lt_mul_left hh' (by positivity)

theorem nested_section_order {a b A : ℝ} (B D : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A)
    (hdis : ∀ t s,cycleVec B.p t≠cycleVec D.p s)
    (hmin : cycleLogY B.p 0<cycleLogY D.p 0)
    (s t : ℝ) (hs : originalGap B.p s=0) (ht : originalGap D.p t=0)
    (hsy : B.p.Y s<Sy b) (hty : D.p.Y t<Sy b) :
    B.p.Y s<D.p.Y t := by
  obtain ⟨s',hs',heS,hs0⟩ := cycle_section_only_right B ha hb hA s hs hsy
  obtain ⟨t',ht',heT,ht0⟩ := cycle_section_only_right D ha hb hA t ht hty
  obtain ⟨u,hu,hu0,hneg,hpos⟩ := cycle_section_right_unique B ha hb hA
  have hs'u : s'=u := by
    rcases lt_trichotomy s' u with h|h|h
    · linarith [hneg s' ⟨hs'.1.le,h⟩]
    · exact h
    · linarith [hpos s' ⟨h,hs'.2.le⟩]
  rw [←hs'u] at hneg hpos
  obtain ⟨hmax,hord⟩ := nested_vgraphs B D ha hb hA hdis hmin
  let G := B.rightGraph ha hb hA
  let H := D.rightGraph ha hb hA
  let z := cycleLogY D.p t'
  have hzH : z∈Icc H.low H.high := by
    have hh : -t'∈Icc H.s H.t := ⟨neg_le_neg ht'.2.le,neg_le_neg ht'.1.le⟩
    have he := And.intro (H.mono.monotoneOn ⟨le_rfl,H.st.le⟩ hh hh.1)
      (H.mono.monotoneOn hh ⟨H.st.le,le_rfl⟩ hh.2)
    change _ ≤ cycleLogY D.p (-(-t')) ∧ cycleLogY D.p (-(-t')) ≤ _ at he
    simpa [z] using he
  have hz : z∈Icc (cycleLogY D.p 0) (cycleLogY D.p D.mid) := by
    rwa [(cycle_vgraph_ranges D ha hb hA).2.2.1,(cycle_vgraph_ranges D ha hb hA).2.2.2] at hzH
  have hzG : z∈Icc G.low G.high := by
    rw [(cycle_vgraph_ranges B ha hb hA).2.2.1,(cycle_vgraph_ranges B ha hb hA).2.2.2]
    exact ⟨hmin.le.trans hz.1,hz.2.trans hmax.le⟩
  let v := -(G.atTime z)
  have hvY : cycleLogY B.p v=z := G.time_value z hzG
  have hvXi : cycleXi B.p v=G.graph z := rfl
  have htXi : cycleXi D.p t'=H.graph z := by
    have hh := H.graph_at (-t') (show -t'∈Icc H.s H.t from ⟨neg_le_neg ht'.2.le,neg_le_neg ht'.1.le⟩)
    change H.graph (cycleLogY D.p (-(-t')))=cycleXi D.p (-(-t')) at hh
    rw [neg_neg] at hh
    exact hh.symm
  have hxi : cycleXi D.p t'<cycleXi B.p v := by rw [hvXi,htXi]; exact (hord z hz).2
  have hX := log_coordinate_X_eq B.p D.p ha hb v t' hvY
  have hY := xi_same_X_reverse B.p D.p ha hb v t' hX hxi
  have hvg : 0<originalGap B.p v := by
    unfold originalGap heightGap cycleVec at ht0 ⊢
    dsimp at ht0 ⊢
    linarith
  have hvtime := G.time_mem z
  change G.atTime z∈Icc (-B.T) (-B.mid) at hvtime
  have hv : v∈Icc B.mid B.T := by unfold v; exact ⟨by linarith [hvtime.2],by linarith [hvtime.1]⟩
  have hsv : s'<v := by
    by_contra! h
    rcases lt_or_eq_of_le h with h|h
    · linarith [hneg v ⟨hv.1,h⟩]
    · rw [h] at hvg
      linarith
  have hsG : -s'∈Icc G.s G.t := ⟨neg_le_neg hs'.2.le,neg_le_neg hs'.1.le⟩
  have hycomp := G.mono hvtime hsG (by unfold v at hsv; linarith : G.atTime z< -s')
  change cycleLogY B.p v<cycleLogY B.p (-(-s')) at hycomp
  rw [neg_neg,hvY] at hycomp
  have hXorder := log_coordinate_X_reverse B.p D.p ha hb s' t' hycomp
  have hYorder : B.p.Y s'<D.p.Y t' := by
    unfold originalGap heightGap cycleVec at hs0 ht0
    dsimp at hs0 ht0
    linarith
  have hYS := congrArg Prod.snd heS
  have hYT := congrArg Prod.snd heT
  change B.p.Y s'=B.p.Y s at hYS
  change D.p.Y t'=D.p.Y t at hYT
  rwa [hYS,hYT] at hYorder

#print axioms nested_section_order
end
end SevenHomoclinic
