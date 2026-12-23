import GraphGeometry
import RotationCorrection
open Set Filter
namespace SevenHomoclinic
noncomputable section

def originalGap {a b A : ℝ} (p : PositivePeriodic a b A) (t : ℝ) := heightGap (cycleVec p t)

theorem xi_gt_one_iff (a b X Y : ℝ) (ha : 1<a) (hb : a<b) (hX : 0<X) :
    1<projXi (projQ a b) (projEps a b) X Y ↔ b*Y<X := by
  have hs : 0<a+b := by linarith
  have hd : 0<b-a := sub_pos.mpr hb
  have h1 : projXi (projQ a b) (projEps a b) X Y-1=2*a*(X-b*Y)/((b-a)*X) := by
    unfold projXi projQ projEps
    field_simp [ne_of_gt hs,ne_of_gt hd,ne_of_gt hX]
    ring
  have hcoef : 0<2*a := by linarith
  constructor
  · intro h
    have hh : 0<2*a*(X-b*Y)/((b-a)*X) := by rwa [←h1,sub_pos]
    have ht := (div_pos_iff.mp hh).resolve_right (by intro h; exact (not_lt_of_ge (mul_pos hd hX).le) h.2)
    exact sub_pos.mp ((mul_pos_iff.mp ht.1).resolve_right (by intro h; linarith [h.1])).2
  · intro h
    have hh : 0<2*a*(X-b*Y)/((b-a)*X) :=
      div_pos (mul_pos hcoef (sub_pos.mpr h)) (mul_pos hd hX)
    rw [←h1] at hh
    exact sub_pos.mp hh

theorem originalGap_deriv {a b A : ℝ} (p : PositivePeriodic a b A) (t : ℝ) :
    HasDerivAt (originalGap p) (f a b A (p.X t) (p.Y t)-g (p.X t) (p.Y t)) t :=
  ((p.dX t).sub (p.dY t)).sub_const 1

theorem cycle_section_right_unique {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A) :
    ∃ t∈Ioo B.mid B.T,originalGap B.p t=0 ∧
      (∀ s∈Ico B.mid t,originalGap B.p s<0) ∧
      (∀ s∈Ioc t B.T,0<originalGap B.p s) := by
  let p := B.p
  have hc : Continuous (originalGap p) := continuous_iff_continuousAt.mpr
    (fun t=>(originalGap_deriv p t).continuousAt)
  have hd (t : ℝ) : DifferentiableAt ℝ (originalGap p) t := (originalGap_deriv p t).differentiableAt
  have hp (t : ℝ) (ht : t∈Ioo B.mid B.T) (he : originalGap p t=0) :
      0<deriv (originalGap p) t := by
    rw [(originalGap_deriv p t).deriv]
    have hs := periodic_strict_saddle_strip a b A ha hb hA p B.nonconstant t
    have hXi := B.rightGap t ht
    rw [cycle_turn_gap] at hXi
    have hXb := (xi_gt_one_iff a b (p.X t) (p.Y t) ha hb (p.positiveX t)).mp (by linarith : 1<cycleXi p t)
    have hg : g (p.X t) (p.Y t)=0 := by
      unfold originalGap cycleVec heightGap at he
      unfold g
      dsimp at he
      rw [he,mul_zero]
    rw [hg,sub_zero]
    exact mul_pos (mul_pos hA (sub_pos.mpr hs)) (sub_pos.mpr hXb)
  have hL : originalGap p B.mid<0 := by
    have hxi : cycleXi p B.mid=1 := by have h:=B.gapMid; rw [cycle_turn_gap] at h; linarith
    have h := projective_XY_identity a b (p.X B.mid) (p.Y B.mid) ha hb (p.positiveX B.mid)
    change originalGap p B.mid=Real.exp (-cycleLogY p B.mid)-1+_*(cycleXi p B.mid-1) at h
    rw [hxi,sub_self,mul_zero,add_zero] at h
    rw [h]
    have he := Real.exp_lt_exp.mpr (neg_lt_zero.mpr B.maxYpos)
    rwa [Real.exp_zero,←sub_neg] at he
  have hR : 0<originalGap p B.T := by
    have hxi0 : cycleXi p 0=1 := by have h:=B.gap0; rw [cycle_turn_gap] at h; linarith
    have hxip := cycle_xi_period_of_period p B.T B.periodic 0
    have hyp := cycle_logY_period_of_period p B.T B.periodic 0
    rw [zero_add] at hxip hyp
    have h := projective_XY_identity a b (p.X B.T) (p.Y B.T) ha hb (p.positiveX B.T)
    change originalGap p B.T=Real.exp (-cycleLogY p B.T)-1+_*(cycleXi p B.T-1) at h
    rw [hxip,hxi0,hyp,sub_self,mul_zero,add_zero] at h
    rw [h]
    have he := Real.exp_lt_exp.mpr (neg_pos.mpr B.minYneg)
    rw [Real.exp_zero] at he
    exact sub_pos.mpr he
  exact unique_upcross_interval _ _ _ B.midTime.2 hc hd hp hL hR

theorem cycle_section_only_right {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A)
    (s : ℝ) (hsg : originalGap B.p s=0) (hy : B.p.Y s<Sy b) :
    ∃ t∈Ioo B.mid B.T,cycleVec B.p t=cycleVec B.p s ∧ originalGap B.p t=0 := by
  obtain ⟨t,ht,he⟩ := B.periodic.exists_mem_Ico B.posT s 0
  rw [zero_add] at ht
  have hsg' : originalGap B.p t=0 := by unfold originalGap at *; rw [←he]; exact hsg
  have hy' : B.p.Y t<Sy b := by
    have hh := congrArg Prod.snd he
    change B.p.Y s=B.p.Y t at hh
    rwa [←hh]
  have hXb : b*B.p.Y t<B.p.X t := by
    have h := (lt_div_iff₀ (sub_pos.mpr (ha.trans hb))).mp hy'
    unfold originalGap heightGap cycleVec at hsg'
    dsimp at hsg'
    linarith
  have hx : 1<cycleXi B.p t := (xi_gt_one_iff a b _ _ ha hb (B.p.positiveX t)).mpr hXb
  have ht1 : B.mid<t := by
    by_contra! h
    rcases lt_or_eq_of_le h with h|h
    · rcases lt_or_eq_of_le ht.1 with ht0|ht0
      · have hg := B.leftGap t ⟨ht0,h⟩
        rw [cycle_turn_gap] at hg
        linarith
      · rw [←ht0] at hx
        have hg := B.gap0
        rw [cycle_turn_gap] at hg
        linarith
    · rw [h] at hx
      have hg := B.gapMid
      rw [cycle_turn_gap] at hg
      linarith
  exact ⟨t,⟨ht1,ht.2⟩,he.symm,hsg'⟩

theorem cycle_section_state_unique {a b A : ℝ} (B : CycleArches a b A)
    (ha : 1<a) (hb : a<b) (hA : 0<A)
    (s t : ℝ) (hs : originalGap B.p s=0) (ht : originalGap B.p t=0)
    (hsy : B.p.Y s<Sy b) (hty : B.p.Y t<Sy b) :
    cycleVec B.p s=cycleVec B.p t := by
  obtain ⟨u,hu,he1,hu0⟩ := cycle_section_only_right B ha hb hA s hs hsy
  obtain ⟨v,hv,he2,hv0⟩ := cycle_section_only_right B ha hb hA t ht hty
  obtain ⟨w,hw,hw0,hneg,hpos⟩ := cycle_section_right_unique B ha hb hA
  have huniq (r : ℝ) (hr : r∈Ioo B.mid B.T) (hr0 : originalGap B.p r=0) : r=w := by
    rcases lt_trichotomy r w with h|h|h
    · have hh := hneg r ⟨hr.1.le,h⟩
      linarith
    · exact h
    · have hh := hpos r ⟨h,hr.2.le⟩
      linarith
  rw [huniq u hu hu0] at he1
  rw [huniq v hv hv0] at he2
  exact he1.symm.trans he2

#print axioms cycle_section_right_unique
#print axioms cycle_section_state_unique
end
end SevenHomoclinic
