import ActualArcs
import Mathlib.Topology.Order.MonotoneConvergence
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

structure Oscillation (u : ℝ→(ℝ×ℝ)) (m : ℝ) where
  lo : ℕ→ℝ
  hi : ℕ→ℝ
  order1 : ∀ n,lo n<hi n
  order2 : ∀ n,hi n<lo (n+1)
  loAxis : ∀ n,heightGap (u (lo n))=0
  hiAxis : ∀ n,heightGap (u (hi n))=0
  loBelow : ∀ n,(u (lo n)).2<m
  hiAbove : ∀ n,m<(u (hi n)).2
  asc : ∀ n,∀ t∈Ioo (lo n) (hi n),0<heightGap (u t)
  desc : ∀ n,∀ t∈Ioo (hi n) (lo (n+1)),heightGap (u t)<0

theorem oscillation_of_unbounded_turns (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (u : ℝ→(ℝ×ℝ)) (hu : regularEndpoint a b A ε ξ u)
    (hunb : ∀ t,∃ s>t,heightGap (u s)=0) :
    Nonempty (Oscillation u (Sy b)) := by
  classical
  let Z := {t : ℝ // heightGap (u t)=0}
  have hex (t : Z) : ∃ s : Z,t.1<s.1 ∧ ∀ q∈Ioo t.1 s.1,heightGap (u q)≠0 := by
    obtain ⟨s,hs,hs0,hno⟩ := next_endpoint_turn a b A ε ξ ha hb hA u hu t.1 t.2 (hunb t.1)
    exact ⟨⟨s,hs0⟩,hs,hno⟩
  choose next hn hno using hex
  have flip (t : Z) := consecutive_endpoint_signs a b A ε ξ ha hb hA u hu t.1 (next t).1
    (hn t) t.2 (next t).2 (hno t)
  obtain ⟨t0,ht0,h0⟩ := hunb 0
  let w0 : Z := ⟨t0,h0⟩
  have hstart : ∃ z : Z,(u z.1).2<Sy b := by
    rcases endpoint_turning_sign a b A ε ξ ha hb hA u hu t0 h0 with h|h
    · exact ⟨w0,h.1⟩
    · exact ⟨next w0,((flip w0).2 h.1).1⟩
  obtain ⟨z0,hz0⟩ := hstart
  let l : ℕ→Z := Nat.rec z0 (fun _ z=>next (next z))
  let r := fun n=>next (l n)
  have hl (n : ℕ) : (u (l n).1).2<Sy b := by
    induction n with
    | zero => exact hz0
    | succ n ih =>
      exact ((flip (r n)).2 (((flip (l n)).1 ih).1)).1
  have hr (n : ℕ) := ((flip (l n)).1 (hl n)).1
  exact ⟨⟨fun n=>(l n).1,fun n=>(r n).1,fun n=>hn (l n),fun n=>hn (r n),
    fun n=>(l n).2,fun n=>(r n).2,hl,hr,
    fun n=>((flip (l n)).1 (hl n)).2,fun n=>((flip (r n)).2 (hr n)).2⟩⟩

theorem oscillation_lo_strictMono {u : ℝ→(ℝ×ℝ)} {m : ℝ} (O : Oscillation u m) :
    StrictMono O.lo := strictMono_nat_of_lt_succ (fun n=>(O.order1 n).trans (O.order2 n))

theorem oscillation_hi_strictMono {u : ℝ→(ℝ×ℝ)} {m : ℝ} (O : Oscillation u m) :
    StrictMono O.hi := strictMono_nat_of_lt_succ (fun n=>(O.order2 n).trans (O.order1 (n+1)))

theorem oscillation_times_tendsto (a b A ε ξ : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (u : ℝ→(ℝ×ℝ)) (hu : regularEndpoint a b A ε ξ u) (O : Oscillation u (Sy b)) :
    Tendsto O.lo atTop atTop ∧ Tendsto O.hi atTop atTop := by
  have hmono := oscillation_lo_strictMono O
  have hB : ¬ BddAbove (range O.lo) := by
    intro hB
    let L := ⨆ n,O.lo n
    have hlim : Tendsto O.lo atTop (𝓝 L) := tendsto_atTop_ciSup hmono.monotone hB
    have hH := (endpoint_H_cont hu).continuousAt.tendsto.comp hlim
    have hH0 : Tendsto ((fun t=>heightGap (u t)) ∘ O.lo) atTop (𝓝 0) := by
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0)) using 1
      funext n
      exact O.loAxis n
    have h0 : heightGap (u L)=0 := tendsto_nhds_unique hH hH0
    have hD : deriv (fun t=>heightGap (u t)) L≠0 :=
      endpoint_H_deriv_nonzero a b A ε ξ ha hb hA u hu L h0
    have hd : HasDerivAt (fun t=>heightGap (u t)) (deriv (fun t=>heightGap (u t)) L) L := by
      have h := heightGap_deriv a b A u (fun t=>(hu t).2.1) L
      rw [h.deriv]
      exact h
    obtain ⟨δ,hδ,hside⟩ := signed_deriv_sides _ L _ hd h0 hD
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim δ hδ
    have hLt (n : ℕ) : O.lo n<L :=
      (hmono (Nat.lt_succ_self n)).trans_le (le_ciSup hB (n+1))
    have hδN : L-O.lo N<δ := by
      have h := hN N le_rfl
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (hLt N))] at h
      linarith
    have hs := hside (L-O.lo N) (sub_pos.mpr (hLt N)) hδN
    have he : L-(L-O.lo N)=O.lo N := by ring
    rcases lt_or_gt_of_ne hD with h|h
    · have hh := (hs.2 h).1
      rw [he,O.loAxis] at hh
      exact (lt_irrefl 0) hh
    · have hh := (hs.1 h).1
      rw [he,O.loAxis] at hh
      exact (lt_irrefl 0) hh
  have hLim : Tendsto O.lo atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    obtain ⟨n,hn⟩ : ∃ n,M<O.lo n := by
      by_contra! h
      exact hB ⟨M,by rintro _ ⟨n,rfl⟩; exact h n⟩
    filter_upwards [eventually_ge_atTop n] with j hj
    exact (le_of_lt hn).trans (hmono.monotone hj)
  exact ⟨hLim,tendsto_atTop_mono (fun n=>le_of_lt (O.order1 n)) hLim⟩

#print axioms oscillation_of_unbounded_turns
#print axioms oscillation_times_tendsto
end
end SevenHomoclinic
