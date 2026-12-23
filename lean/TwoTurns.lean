import ArcNestingLocal
open Set Filter
namespace SevenHomoclinic
noncomputable section

theorem cycle_turn_period_of_period {a b A : ℝ} (p : PositivePeriodic a b A) (T : ℝ)
    (hp : Function.Periodic (cycleVec p) T) :
    Function.Periodic (cycleTurnVec p) T := by
  intro t
  have hx := congrArg Prod.fst (hp t)
  have hy := congrArg Prod.snd (hp t)
  change p.X (t+T)=p.X t at hx
  change p.Y (t+T)=p.Y t at hy
  unfold cycleTurnVec cycleXi cycleLogY
  rw [hx,hy]

theorem cycle_turn_injOn {a b A : ℝ} (p : PositivePeriodic a b A) (ha : 1<a) (hb : a<b)
    (T : ℝ) (hi : Set.InjOn (cycleVec p) (Ico 0 T)) :
    Set.InjOn (cycleTurnVec p) (Ico 0 T) := by
  intro s hs t ht he
  exact hi hs ht (cycle_turn_injective_at a b A ha hb p p s t he)

theorem cycle_turn_neighbor (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) (t : ℝ)
    (h0 : heightGap (cycleTurnVec p t)=0) :
    ((∃ s>t,heightGap (cycleTurnVec p s)=0)→
      ∃ s>t,heightGap (cycleTurnVec p s)=0 ∧ ∀ r∈Ioo t s,heightGap (cycleTurnVec p r)≠0) ∧
    ((∃ s<t,heightGap (cycleTurnVec p s)=0)→
      ∃ s<t,heightGap (cycleTurnVec p s)=0 ∧ ∀ r∈Ioo s t,heightGap (cycleTurnVec p r)≠0) := by
  let H := fun r=>heightGap (cycleTurnVec p r)
  have hc : Continuous H := by
    unfold H heightGap
    exact ((cycle_turn_cont a b A ha hb hA p hn).fst.sub (cycle_turn_cont a b A ha hb hA p hn).snd).sub continuous_const
  have hd : HasDerivAt H (deriv H t) t :=
    (cycle_turn_deriv a b A ha hb hA p hn t).differentiableAt.hasDerivAt
  have hdne : deriv H t≠0 := by
    rcases cycle_turn_sign a b A ha hb hA p hn t h0 with h|h
    · exact ne_of_gt h.2
    · exact ne_of_lt h.2
  exact ⟨first_later_turn H hc t _ hd h0 hdne,last_earlier_turn H hc t _ hd h0 hdne⟩

theorem cycle_exactly_two_turns (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) (T : ℝ) (hT : 0<T)
    (hp : Function.Periodic (cycleVec p) T) (hi : Set.InjOn (cycleVec p) (Ico 0 T))
    (h0 : heightGap (cycleTurnVec p 0)=0)
    (hmin : ∀ t,(cycleTurnVec p 0).2≤(cycleTurnVec p t).2)
    (hminneg : (cycleTurnVec p 0).2<0) :
    ∃ s∈Ioo 0 T,heightGap (cycleTurnVec p s)=0 ∧
      (∀ r∈Ioo 0 s,0<heightGap (cycleTurnVec p r)) ∧
      (∀ r∈Ioo s T,heightGap (cycleTurnVec p r)<0) := by
  let u := cycleTurnVec p
  let H := fun t=>heightGap (u t)
  have hp' := cycle_turn_period_of_period p T hp
  have hi' := cycle_turn_injOn p ha hb T hi
  have hT0 : u T=u 0 := by simpa using hp' 0
  have hTzero : H T=0 := by unfold H; rw [hT0]; exact h0
  have hTneg : (u T).2<0 := by rw [hT0]; exact hminneg
  obtain ⟨s,hs,hs0,hno1⟩ := (cycle_turn_neighbor a b A ha hb hA p hn 0 h0).1 ⟨T,hT,hTzero⟩
  have hsTle : s≤T := by
    by_contra! h
    exact hno1 T ⟨hT,h⟩ hTzero
  obtain ⟨hspos,hpos1⟩ := (cycle_consecutive_turns a b A ha hb hA p hn 0 s hs h0 hs0 hno1).1 hminneg
  have hsT : s<T := by
    rcases lt_or_eq_of_le hsTle with h|h
    · exact h
    · rw [h] at hspos
      linarith
  obtain ⟨t,ht,ht0,hno2⟩ := (cycle_turn_neighbor a b A ha hb hA p hn s hs0).1 ⟨T,hsT,hTzero⟩
  have htTle : t≤T := by
    by_contra! h
    exact hno2 T ⟨hsT,h⟩ hTzero
  obtain ⟨htneg,hneg2⟩ := (cycle_consecutive_turns a b A ha hb hA p hn s t ht hs0 ht0 hno2).2 hspos
  rcases lt_or_eq_of_le htTle with htT|htT
  · exfalso
    -- Last descending and last ascending arcs before the initial state returns.
    obtain ⟨r,hr,hr0,hnor⟩ := (cycle_turn_neighbor a b A ha hb hA p hn T hTzero).2 ⟨t,htT,ht0⟩
    have htrle : t≤r := by
      by_contra! h
      exact hnor t ⟨h,htT⟩ ht0
    have hrpos : 0<(u r).2 := by
      have hh := cycle_turn_sign a b A ha hb hA p hn r hr0
      rcases hh with hh|hh
      · have htmp := (cycle_consecutive_turns a b A ha hb hA p hn r T hr hr0 hTzero hnor).1 hh.1
        linarith [htmp.1]
      · exact hh.1
    have htr : t<r := by
      rcases lt_or_eq_of_le htrle with h|h
      · exact h
      · rw [←h] at hrpos; linarith
    obtain ⟨hTneg',hnegR⟩ := (cycle_consecutive_turns a b A ha hb hA p hn r T hr hr0 hTzero hnor).2 hrpos
    obtain ⟨q,hq,hq0,hnoq⟩ := (cycle_turn_neighbor a b A ha hb hA p hn r hr0).2 ⟨t,htr,ht0⟩
    have htq : t≤q := by
      by_contra! h
      exact hnoq t ⟨h,htr⟩ ht0
    have hqneg : (u q).2<0 := by
      rcases cycle_turn_sign a b A ha hb hA p hn q hq0 with h|h
      · exact h.1
      · have hh := (cycle_consecutive_turns a b A ha hb hA p hn q r hq hq0 hr0 hnoq).2 h.1
        linarith [hh.1]
    obtain ⟨hrpos',hposQ⟩ := (cycle_consecutive_turns a b A ha hb hA p hn q r hq hq0 hr0 hnoq).1 hqneg
    have ht0lt : 0<t := hs.trans ht
    have hq0lt : 0<q := ht0lt.trans_le htq
    have hqT : q<T := hq.trans hr
    have hstrictMin (z : ℝ) (hz : z∈Ioo 0 T) (he : H z=0) : (u 0).2<(u z).2 := by
      refine lt_of_le_of_ne (hmin z) ?_
      intro hh
      have h1 : (u z).1=(u 0).1 := by unfold H heightGap at he; unfold heightGap at h0; linarith
      have heq : u z=u 0 := Prod.ext h1 hh.symm
      exact (ne_of_gt hz.1) (hi' (show z∈Ico 0 T from ⟨hz.1.le,hz.2⟩) ⟨le_rfl,hT⟩ heq)
    have hminT := hstrictMin t ⟨ht0lt,htT⟩ ht0
    have hminQ := hstrictMin q ⟨hq0lt,hqT⟩ hq0
    obtain ⟨C,hCs,hCt⟩ := cycle_ascending_arc a b A ha hb hA p hn 0 s hs h0 hs0 hpos1
    obtain ⟨D,hDs,hDt⟩ := cycle_ascending_arc a b A ha hb hA p hn q r hq hq0 hr0 hposQ
    have hdisA (x : ℝ) (hx : x∈Icc C.s C.t) (y : ℝ) (hy : y∈Icc D.s D.t) : u x≠u y := by
      rw [hCs,hCt] at hx
      rw [hDs,hDt] at hy
      intro he
      have hh := hi' ⟨hx.1,hx.2.trans_lt hsT⟩ ⟨hq0lt.le.trans hy.1,hy.2.trans_lt hr⟩ he
      linarith [hx.2,hy.1,ht,htq]
    have hCA : C.low<0 ∧ 0<C.high := by unfold AscendingArc.low AscendingArc.high; rw [hCs,hCt]; exact ⟨hminneg,hspos⟩
    have hDA : D.low<0 ∧ 0<D.high := by unfold AscendingArc.low AscendingArc.high; rw [hDs,hDt]; exact ⟨hqneg,hrpos⟩
    have hLA : C.low<D.low := by unfold AscendingArc.low; rw [hCs,hDs]; exact hminQ
    have hAord := ascending_arc_nesting_local C D hdisA 0 hCA hDA hLA
    unfold AscendingArc.high at hAord
    rw [hCt,hDt] at hAord
    obtain ⟨E,hEs,hEt⟩ := cycle_descending_arc a b A ha hb hA p hn r T hr hr0 hTzero hnegR
    obtain ⟨F,hFs,hFt⟩ := cycle_descending_arc a b A ha hb hA p hn s t ht hs0 ht0 hneg2
    have hdisD (x : ℝ) (hx : x∈Icc E.s E.t) (y : ℝ) (hy : y∈Icc F.s F.t) : u x≠u y := by
      rw [hEs,hEt] at hx
      rw [hFs,hFt] at hy
      intro he
      rcases lt_or_eq_of_le hx.2 with h|h
      · have hh := hi' ⟨(ht0lt.trans htr).le.trans hx.1,h⟩ ⟨hs.le.trans hy.1,hy.2.trans_lt htT⟩ he
        linarith [hx.1,hy.2,htr]
      · rw [h,hT0] at he
        have hh := hi' ⟨le_rfl,hT⟩ ⟨hs.le.trans hy.1,hy.2.trans_lt htT⟩ he
        linarith [hy.1,hs]
    have hED : E.low<0 ∧ 0<E.high := by unfold DescendingArc.low DescendingArc.high; rw [hEs,hEt]; exact ⟨hTneg,hrpos⟩
    have hFD : F.low<0 ∧ 0<F.high := by unfold DescendingArc.low DescendingArc.high; rw [hFs,hFt]; exact ⟨htneg,hspos⟩
    have hLD : E.low<F.low := by unfold DescendingArc.low; rw [hEt,hFt]; change (u T).2<(u t).2; rw [hT0]; exact hminT
    have hDord := descending_arc_nesting_local E F hdisD 0 hED hFD hLD
    unfold DescendingArc.high at hDord
    rw [hEs,hFs] at hDord
    exact (lt_asymm hAord hDord)
  · rw [htT] at hneg2
    exact ⟨s,⟨hs,hsT⟩,hs0,hpos1,hneg2⟩

#print axioms cycle_exactly_two_turns
end
end SevenHomoclinic
