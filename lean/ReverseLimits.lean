import RestoringOscillation
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem reverse_axis {u : ℝ→(ℝ×ℝ)} (t : ℝ) (ht : heightGap (reversedReflect u t)=0) :
    heightGap (u (-t))=0 := by
  unfold reversedReflect at ht
  rwa [reflect_gap,neg_eq_zero] at ht

theorem reverse_extrema_limits (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A) (hε : 0<ε)
    (u : ℝ→(ℝ×ℝ)) (hu : regularEndpoint a b A ε ξ u) (hinj : Function.Injective u)
    (O : Oscillation (reversedReflect u) (Sy b)) :
    ∃ l r : ℝ, ε≤l ∧ l≤Sy b-ξ ∧ Sy b+ξ≤r ∧ r≤Sy a ∧
      Tendsto (fun n=>(u (-(O.lo n))).2) atTop (𝓝 l) ∧
      Tendsto (fun n=>(u (-(O.hi n))).2) atTop (𝓝 r) := by
  let L := fun n=>(u (-(O.lo n))).2
  let U := fun n=>(u (-(O.hi n))).2
  have hLlow (n : ℕ) : ε≤L n := (hu (-(O.lo n))).1.2.2.1
  have hUhigh (n : ℕ) : U n≤Sy a := (hu (-(O.hi n))).1.2.2.2.1
  have hLhi (n : ℕ) : L n≤Sy b-ξ := by
    have hh := (hu (-(O.lo n))).1.2.2.2.2
    have ha' : (u (-(O.lo n))).2<Sy b := O.loBelow n
    rw [axis_focus_distance b (ha.trans hb) _ (reverse_axis _ (O.loAxis n)),abs_of_neg (sub_neg.mpr ha')] at hh
    dsimp [L]
    linarith
  have hUlo (n : ℕ) : Sy b+ξ≤U n := by
    have hh := (hu (-(O.hi n))).1.2.2.2.2
    have ha' : Sy b<(u (-(O.hi n))).2 := O.hiAbove n
    rw [axis_focus_distance b (ha.trans hb) _ (reverse_axis _ (O.hiAxis n)),abs_of_pos (sub_pos.mpr ha')] at hh
    dsimp [U]
    linarith
  have hs : ∃ l r : ℝ,Tendsto L atTop (𝓝 l) ∧ Tendsto U atTop (𝓝 r) := by
    have hR := restoring_reverse (restoring_endpoint a b A ε ξ ha hb hA hε u hu)
    rcases restoring_extrema_strict_order (reversedReflect u) (Sy b) hR
      (reversed_reflect_injective hinj) O with h|h
    · exact ⟨_,_,tendsto_atTop_ciSup h.1.monotone ⟨_,by rintro _ ⟨n,rfl⟩;exact hLhi n⟩,
        tendsto_atTop_ciInf h.2.antitone ⟨_,by rintro _ ⟨n,rfl⟩;exact hUlo n⟩⟩
    · exact ⟨_,_,tendsto_atTop_ciInf h.1.antitone ⟨_,by rintro _ ⟨n,rfl⟩;exact hLlow n⟩,
        tendsto_atTop_ciSup h.2.monotone ⟨_,by rintro _ ⟨n,rfl⟩;exact hUhigh n⟩⟩
  obtain ⟨l,r,hl,hr⟩ := hs
  exact ⟨l,r,le_of_tendsto_of_tendsto' tendsto_const_nhds hl hLlow,
    le_of_tendsto_of_tendsto' hl tendsto_const_nhds hLhi,
    le_of_tendsto_of_tendsto' tendsto_const_nhds hr hUlo,
    le_of_tendsto_of_tendsto' hr tendsto_const_nhds hUhigh,hl,hr⟩

theorem reverse_extrema_state_limit {u : ℝ→(ℝ×ℝ)} {m : ℝ} (O : Oscillation (reversedReflect u) m)
    (l r : ℝ) (hL : Tendsto (fun n=>(u (-O.lo n)).2) atTop (𝓝 l))
    (hU : Tendsto (fun n=>(u (-O.hi n)).2) atTop (𝓝 r)) :
    Tendsto (fun n=>u (-O.lo n)) atTop (𝓝 (1+l,l)) ∧
      Tendsto (fun n=>u (-O.hi n)) atTop (𝓝 (1+r,r)) := by
  have h1 (n : ℕ) : (u (-O.lo n)).1=1+(u (-O.lo n)).2 := by
    have hh := reverse_axis _ (O.loAxis n)
    unfold heightGap at hh
    linarith
  have h2 (n : ℕ) : (u (-O.hi n)).1=1+(u (-O.hi n)).2 := by
    have hh := reverse_axis _ (O.hiAxis n)
    unfold heightGap at hh
    linarith
  constructor
  · have hh := (hL.const_add 1).prodMk_nhds hL
    convert hh using 1
    funext n
    exact Prod.ext (h1 n) rfl
  · have hh := (hU.const_add 1).prodMk_nhds hU
    convert hh using 1
    funext n
    exact Prod.ext (h2 n) rfl

#print axioms reverse_extrema_limits
#print axioms reverse_extrema_state_limit
end
end SevenHomoclinic
