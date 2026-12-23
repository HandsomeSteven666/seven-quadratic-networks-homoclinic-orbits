import ShiftedCycle
open Set Filter
namespace SevenHomoclinic
noncomputable section

structure CycleCuts {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A) (L R : ℝ) where
  uL : ℝ := (B.upperGraph ha hb hA).atTime L
  uR : ℝ := (B.upperGraph ha hb hA).atTime R
  dR : ℝ := -((B.lowerGraph ha hb hA).atTime R)
  dL : ℝ := -((B.lowerGraph ha hb hA).atTime L)
  uL_eq : uL=(B.upperGraph ha hb hA).atTime L
  uR_eq : uR=(B.upperGraph ha hb hA).atTime R
  dR_eq : dR=-((B.lowerGraph ha hb hA).atTime R)
  dL_eq : dL=-((B.lowerGraph ha hb hA).atTime L)
  a0 : B.leftTurn≤uL
  a1 : uL<uR
  a2 : uR<B.rightTurn
  a3 : B.rightTurn<dR
  a4 : dR<dL
  a5 : dL≤B.T+B.leftTurn
  middleStart : B.mid<uR
  middleEnd : dR<B.T
  x_uL : cycleXi B.p uL=L
  x_uR : cycleXi B.p uR=R
  x_dL : cycleXi B.p dL=L
  x_dR : cycleXi B.p dR=R

theorem graph_time_strict_mono {x y : ℝ→ℝ} (G : IncreasingGraph x y) :
    StrictMonoOn G.atTime (Icc G.low G.high) := by
  intro l hl r hr hlr
  by_contra! h
  have hh := G.mono.monotoneOn (G.time_mem r) (G.time_mem l) h
  rw [G.time_value _ hr,G.time_value _ hl] at hh
  exact (not_lt_of_ge hh) hlr

def cycle_cut_arcs {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (hL : cycleXi B.p B.leftTurn≤L) (hLR : L<R)
    (hR : R<cycleXi B.p B.rightTurn) (hR1 : 1<R) : CycleCuts B ha hb hA L R := by
  let U := B.upperGraph ha hb hA
  let D := B.lowerGraph ha hb hA
  obtain ⟨hUlo,hUhi,hDlo,hDhi⟩ := cycle_hgraph_ranges B ha hb hA
  have hUL : L∈Icc U.low U.high := ⟨hL,(hLR.trans hR).le⟩
  have hUR : R∈Ioo U.low U.high := ⟨hL.trans_lt hLR,hR⟩
  have hDL : L∈Icc D.low D.high := by rw [hDlo,hDhi]; exact ⟨hL,(hLR.trans hR).le⟩
  have hDR : R∈Ioo D.low D.high := by rw [hDlo,hDhi]; exact ⟨hL.trans_lt hLR,hR⟩
  have huL := U.time_mem L
  have huR := U.time_strict_inside R hUR
  have hdL := D.time_mem L
  have hdR := D.time_strict_inside R hDR
  change D.atTime L∈Icc (-(B.T+B.leftTurn)) (-B.rightTurn) at hdL
  change D.atTime R∈Ioo (-(B.T+B.leftTurn)) (-B.rightTurn) at hdR
  have huLm := graph_time_strict_mono U hUL (Ioo_subset_Icc_self hUR) hLR
  have hdLm := graph_time_strict_mono D hDL (Ioo_subset_Icc_self hDR) hLR
  have huLx := U.time_value L hUL
  have huRx := U.time_value R (Ioo_subset_Icc_self hUR)
  have hdLx := D.time_value L hDL
  have hdRx := D.time_value R (Ioo_subset_Icc_self hDR)
  have hxiMid : cycleXi B.p B.mid=1 := by have h:=B.gapMid; rw [cycle_turn_gap] at h; linarith
  have hxi0 : cycleXi B.p 0=1 := by have h:=B.gap0; rw [cycle_turn_gap] at h; linarith
  have hxiT := cycle_xi_period_of_period B.p B.T B.periodic 0
  rw [zero_add,hxi0] at hxiT
  have hmid : B.mid<U.atTime R := by
    by_contra! h
    have hh := U.mono.monotoneOn (U.time_mem R) ⟨B.leftTime.2.le,B.rightTime.1.le⟩ h
    rw [huRx,hxiMid] at hh
    linarith
  have hT : -D.atTime R<B.T := by
    by_contra! h
    have hh := D.mono.monotoneOn (D.time_mem R)
      (show -B.T∈Icc D.s D.t from ⟨by change -(B.T+B.leftTurn)≤-B.T; linarith [B.leftTime.1],
        by change -B.T≤-B.rightTurn; linarith [B.rightTime.2]⟩) (by linarith)
    change cycleXi B.p (-D.atTime R)≤cycleXi B.p (-(-B.T)) at hh
    change cycleXi B.p (-D.atTime R)=R at hdRx
    rw [neg_neg,hxiT,hdRx] at hh
    linarith
  exact ⟨U.atTime L,U.atTime R,-D.atTime R,-D.atTime L,rfl,rfl,rfl,rfl,huL.1,huLm,huR.2,
    by linarith [hdR.2],neg_lt_neg hdLm,by linarith [hdL.1],hmid,hT,huLx,huRx,hdLx,hdRx⟩

theorem cycle_cut_right_x {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R) (t : ℝ) (ht : t∈Icc C.uR C.dR) :
    R≤cycleXi B.p t := by
  rcases le_total t B.rightTurn with h|h
  · have hm := arch_Xi_strict_increasing a b A ha hb hA B
    have hh := hm.monotoneOn
      ⟨C.a0.trans C.a1.le,C.a2.le⟩
      ⟨(C.a0.trans C.a1.le).trans ht.1,h⟩ ht.1
    rwa [C.x_uR] at hh
  · have hm := arch_Xi_strict_decreasing a b A ha hb hA B
    have hh := hm.antitoneOn
      ⟨h,ht.2.trans (C.a4.le.trans C.a5)⟩
      ⟨C.a3.le,C.a4.le.trans C.a5⟩ ht.2
    rwa [C.x_dR] at hh

theorem cycle_cut_left_x {a b A : ℝ} (B : CycleArches a b A) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (L R : ℝ) (C : CycleCuts B ha hb hA L R) (t : ℝ)
    (ht : t∈Icc B.leftTurn C.uL ∨ t∈Icc C.dL (B.T+B.leftTurn)) :
    cycleXi B.p t≤L := by
  rcases ht with ht|ht
  · have hm := arch_Xi_strict_increasing a b A ha hb hA B
    have hh := hm.monotoneOn ⟨ht.1,ht.2.trans (C.a1.le.trans C.a2.le)⟩
      ⟨C.a0,C.a1.le.trans C.a2.le⟩ ht.2
    rwa [C.x_uL] at hh
  · have hm := arch_Xi_strict_decreasing a b A ha hb hA B
    have hh := hm.antitoneOn ⟨C.a3.le.trans C.a4.le,C.a5⟩
      ⟨(C.a3.le.trans C.a4.le).trans ht.1,ht.2⟩ ht.1
    rwa [C.x_dL] at hh

#print axioms cycle_cut_arcs
#print axioms cycle_cut_right_x
#print axioms cycle_cut_left_x
end
end SevenHomoclinic
