import RestoringData
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem restoring_oscillation_of_unbounded_turns (u : ℝ→(ℝ×ℝ)) (m : ℝ) (hu : RestoringData u m)
    (hunb : ∀ t,∃ s>t,heightGap (u s)=0) :
    Nonempty (Oscillation u m) := by
  classical
  let Z := {t : ℝ // heightGap (u t)=0}
  have hex (t : Z) : ∃ s : Z,t.1<s.1 ∧ ∀ q∈Ioo t.1 s.1,heightGap (u q)≠0 := by
    obtain ⟨s,hs,hs0,hno⟩ := restoring_next_turn hu t.1 t.2 (hunb t.1)
    exact ⟨⟨s,hs0⟩,hs,hno⟩
  choose next hn hno using hex
  have flip (t : Z) := restoring_consecutive_signs hu t.1 (next t).1
    (hn t) t.2 (next t).2 (hno t)
  obtain ⟨t0,ht0,h0⟩ := hunb 0
  let w0 : Z := ⟨t0,h0⟩
  have hstart : ∃ z : Z,(u z.1).2<m := by
    rcases hu.turning t0 h0 with h|h
    · exact ⟨w0,h.1⟩
    · exact ⟨next w0,((flip w0).2 h.1).1⟩
  obtain ⟨z0,hz0⟩ := hstart
  let l : ℕ→Z := Nat.rec z0 (fun _ z=>next (next z))
  let r := fun n=>next (l n)
  have hl (n : ℕ) : (u (l n).1).2<m := by
    induction n with
    | zero => exact hz0
    | succ n ih =>
      exact ((flip (r n)).2 (((flip (l n)).1 ih).1)).1
  have hr (n : ℕ) := ((flip (l n)).1 (hl n)).1
  exact ⟨⟨fun n=>(l n).1,fun n=>(r n).1,fun n=>hn (l n),fun n=>hn (r n),
    fun n=>(l n).2,fun n=>(r n).2,hl,hr,
    fun n=>((flip (l n)).1 (hl n)).2,fun n=>((flip (r n)).2 (hr n)).2⟩⟩

theorem restoring_extrema_strict_order (u : ℝ→(ℝ×ℝ)) (m : ℝ)
    (hu : RestoringData u m) (hinj : Function.Injective u)
    (O : Oscillation u m) :
    let L := fun n=>(u (O.lo n)).2
    let U := fun n=>(u (O.hi n)).2
    (StrictMono L ∧ StrictAnti U) ∨ (StrictAnti L ∧ StrictMono U) := by
  intro L U
  choose up hup1 hup2 using (fun n=>restoring_ascending hu
    (O.lo n) (O.hi n) (O.order1 n) (O.loAxis n) (O.hiAxis n) (O.asc n))
  choose down hdown1 hdown2 using (fun n=>restoring_descending hu
    (O.hi n) (O.lo (n+1)) (O.order2 n) (O.hiAxis n) (O.loAxis (n+1)) (O.desc n))
  have hupL (n : ℕ) : (up n).low=L n := by unfold AscendingArc.low L; rw [hup1]
  have hupU (n : ℕ) : (up n).high=U n := by unfold AscendingArc.high U; rw [hup2]
  have hdL (n : ℕ) : (down n).low=L (n+1) := by unfold DescendingArc.low L; rw [hdown2]
  have hdU (n : ℕ) : (down n).high=U n := by unfold DescendingArc.high U; rw [hdown1]
  have hAsc (n : ℕ) : (L n<L (n+1) ↔ U (n+1)<U n) ∧
      (L (n+1)<L n ↔ U n<U (n+1)) := by
    have hsep : (up n).t<(up (n+1)).s := by rw [hup2,hup1]; exact O.order2 n
    have hh := asc_nesting_both (up n) (up (n+1)) hinj hsep m
      (by rw [hupL,hupU]; exact ⟨O.loBelow n,O.hiAbove n⟩)
      (by rw [hupL,hupU]; exact ⟨O.loBelow (n+1),O.hiAbove (n+1)⟩)
    simpa only [hupL,hupU] using hh
  have hDesc (n : ℕ) : (L (n+1)<L (n+2) ↔ U (n+1)<U n) ∧
      (L (n+2)<L (n+1) ↔ U n<U (n+1)) := by
    have hsep : (down n).t<(down (n+1)).s := by rw [hdown2,hdown1]; exact O.order1 (n+1)
    have hh := desc_nesting_both (down n) (down (n+1)) hinj hsep m
      (by rw [hdL,hdU]; exact ⟨O.loBelow (n+1),O.hiAbove n⟩)
      (by rw [hdL,hdU]; exact ⟨O.loBelow (n+2),O.hiAbove (n+1)⟩)
    simpa only [hdL,hdU] using hh
  have hne : L 0≠L 1 := by
    intro he
    have hh := axis_height_inj hinj (O.lo 0) (O.lo 1) (O.loAxis 0) (O.loAxis 1) he
    exact (ne_of_lt ((oscillation_lo_strictMono O) (by omega : 0<1))) hh
  rcases lt_or_gt_of_ne hne with h0|h0
  · have hl (n : ℕ) : L n<L (n+1) := by
      induction n with
      | zero => exact h0
      | succ n ih => exact (hDesc n).1.mpr ((hAsc n).1.mp ih)
    exact Or.inl ⟨strictMono_nat_of_lt_succ hl,strictAnti_nat_of_succ_lt (fun n=>(hAsc n).1.mp (hl n))⟩
  · have hl (n : ℕ) : L (n+1)<L n := by
      induction n with
      | zero => exact h0
      | succ n ih => exact (hDesc n).2.mpr ((hAsc n).2.mp ih)
    exact Or.inr ⟨strictAnti_nat_of_succ_lt hl,strictMono_nat_of_lt_succ (fun n=>(hAsc n).2.mp (hl n))⟩


#print axioms restoring_oscillation_of_unbounded_turns
#print axioms restoring_extrema_strict_order
end
end SevenHomoclinic
