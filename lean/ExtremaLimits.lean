import ExtremaOrder
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem axis_focus_distance (b : ℝ) (hb : 1<b) (z : ℝ×ℝ) (haxis : heightGap z=0) :
    ‖focusPair b z‖=|z.2-Sy b| := by
  have hS : Sx b-Sy b-1=0 := by
    unfold Sx Sy
    field_simp [ne_of_gt (sub_pos.mpr hb)]
  have he : z.1=z.2+1 := by unfold heightGap at haxis; linarith
  have h2 : z.1-Sx b-(z.2-Sy b)=0 := by linarith
  unfold focusPair
  rw [h2,Prod.norm_def,Real.norm_eq_abs,norm_zero,max_eq_left (abs_nonneg _)]

theorem extrema_height_limits (a b A ε ξ : ℝ) (hb : 1<b) (hε : 0<ε)
    (u : ℝ→(ℝ×ℝ)) (hu : regularEndpoint a b A ε ξ u) (hinj : Function.Injective u)
    (O : Oscillation u (Sy b)) :
    ∃ l r : ℝ, ε≤l ∧ l≤Sy b-ξ ∧ Sy b+ξ≤r ∧ r≤Sy a ∧
      Tendsto (fun n=>(u (O.lo n)).2) atTop (𝓝 l) ∧
      Tendsto (fun n=>(u (O.hi n)).2) atTop (𝓝 r) := by
  let L := fun n=>(u (O.lo n)).2
  let U := fun n=>(u (O.hi n)).2
  have hLlow (n : ℕ) : ε≤L n := (hu (O.lo n)).1.2.2.1
  have hUhigh (n : ℕ) : U n≤Sy a := (hu (O.hi n)).1.2.2.2.1
  have hLhi (n : ℕ) : L n≤Sy b-ξ := by
    have hh := (hu (O.lo n)).1.2.2.2.2
    rw [axis_focus_distance b hb _ (O.loAxis n),abs_of_neg (sub_neg.mpr (O.loBelow n))] at hh
    dsimp [L]
    linarith
  have hUlo (n : ℕ) : Sy b+ξ≤U n := by
    have hh := (hu (O.hi n)).1.2.2.2.2
    rw [axis_focus_distance b hb _ (O.hiAxis n),abs_of_pos (sub_pos.mpr (O.hiAbove n))] at hh
    dsimp [U]
    linarith
  have hs : ∃ l r : ℝ,Tendsto L atTop (𝓝 l) ∧ Tendsto U atTop (𝓝 r) := by
    rcases extrema_strict_order a b A ε ξ hε u hu hinj O with h|h
    · exact ⟨_,_,tendsto_atTop_ciSup h.1.monotone ⟨_,by rintro _ ⟨n,rfl⟩;exact hLhi n⟩,
        tendsto_atTop_ciInf h.2.antitone ⟨_,by rintro _ ⟨n,rfl⟩;exact hUlo n⟩⟩
    · exact ⟨_,_,tendsto_atTop_ciInf h.1.antitone ⟨_,by rintro _ ⟨n,rfl⟩;exact hLlow n⟩,
        tendsto_atTop_ciSup h.2.monotone ⟨_,by rintro _ ⟨n,rfl⟩;exact hUhigh n⟩⟩
  obtain ⟨l,r,hl,hr⟩ := hs
  exact ⟨l,r,le_of_tendsto_of_tendsto' tendsto_const_nhds hl hLlow,
    le_of_tendsto_of_tendsto' hl tendsto_const_nhds hLhi,
    le_of_tendsto_of_tendsto' tendsto_const_nhds hr hUlo,
    le_of_tendsto_of_tendsto' hr tendsto_const_nhds hUhigh,hl,hr⟩

#print axioms axis_focus_distance
#print axioms extrema_height_limits
end
end SevenHomoclinic
