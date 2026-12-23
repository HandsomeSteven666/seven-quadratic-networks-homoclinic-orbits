import FlowTaylor
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

def CycleBox.totalTime {a b : ℝ} (C : CycleBox a b) (q : ℝ×ℝ) : ℝ := by
  classical
  exact if h : q∈C.R.U then C.R.time ⟨q,h⟩ else 0

theorem totalTime_eq {a b : ℝ} (C : CycleBox a b) (q : ℝ×ℝ) (hq : q∈C.R.U) :
    C.totalTime q=C.R.time ⟨q,hq⟩ := by unfold CycleBox.totalTime; rw [dif_pos hq]

theorem totalTime_contAt {a b : ℝ} (C : CycleBox a b) (q : ℝ×ℝ) (hq : q∈C.R.U) :
    ContinuousAt C.totalTime q := by
  have hc : ContinuousOn C.totalTime C.R.U := by
    apply continuousOn_iff_continuous_restrict.mpr
    have hh : (fun q : C.R.U=>C.totalTime q) = C.R.time := funext (fun q=>totalTime_eq C q q.2)
    change Continuous (fun q : C.R.U=>C.totalTime q)
    rw [hh]
    exact return_time_cont C.R
  exact (hc q hq).continuousAt (C.openU.mem_nhds hq)

structure ReturnSetup (a b : ℝ) where
  C : CycleBox a b
  A : ℝ
  y : ℝ
  qmem : (A,y)∈C.R.U
  fixpoint : C.displacement ⟨(A,y),qmem⟩=0
  positiveA : 0<A
  yBelow : y<Sy b
  aGt : 1<a
  bGt : a<b

def ReturnSetup.B {a b : ℝ} (S : ReturnSetup a b) := S.C.P.B S.A
def ReturnSetup.z {a b : ℝ} (S : ReturnSetup a b) := sectionPoint S.y
def ReturnSetup.T {a b : ℝ} (S : ReturnSetup a b) := S.C.R.time ⟨(S.A,S.y),S.qmem⟩
def ReturnSetup.u {a b : ℝ} (S : ReturnSetup a b) := S.B.flow S.z
def ReturnSetup.v {a b : ℝ} (S : ReturnSetup a b) (h : ℝ) := S.B.flow (sectionPoint (S.y+h))
def ReturnSetup.τ {a b : ℝ} (S : ReturnSetup a b) (h : ℝ) := S.C.totalTime (S.A,S.y+h)
def ReturnSetup.vel {a b : ℝ} (S : ReturnSetup a b) := normalField a b S.A S.z
def ReturnSetup.lam {a b : ℝ} (S : ReturnSetup a b) := S.vel.1-S.vel.2

theorem setup_good_eventually {a b : ℝ} (S : ReturnSetup a b) :
    ∀ᶠ h in 𝓝 (0:ℝ),(S.A,S.y+h)∈S.C.R.U := by
  have hc : Continuous (fun h : ℝ=>(S.A,S.y+h)) := continuous_const.prodMk (continuous_const.add continuous_id)
  have hn := S.C.openU.mem_nhds S.qmem
  have hc0 : ContinuousAt (fun h : ℝ=>(S.A,S.y+h)) 0 := hc.continuousAt
  have hn0 : S.C.R.U ∈ 𝓝 (S.A,S.y+(0:ℝ)) := by simpa using hn
  exact hc0 hn0

theorem setup_time_tendsto {a b : ℝ} (S : ReturnSetup a b) :
    Tendsto S.τ (𝓝 (0:ℝ)) (𝓝 S.T) := by
  have hc : Continuous (fun h : ℝ=>(S.A,S.y+h)) := continuous_const.prodMk (continuous_const.add continuous_id)
  have hc0 : Tendsto (fun h : ℝ=>(S.A,S.y+h)) (𝓝 0) (𝓝 (S.A,S.y)) := by
    simpa using (hc.continuousAt (x:=0)).tendsto
  have h := (totalTime_contAt S.C (S.A,S.y) S.qmem).tendsto.comp hc0
  simpa [ReturnSetup.τ,ReturnSetup.T,totalTime_eq S.C _ S.qmem,Function.comp_def] using h

theorem setup_base_return {a b : ℝ} (S : ReturnSetup a b) :
    S.u S.T=S.z := by
  have hy : (S.u S.T).2=S.y := sub_eq_zero.mp S.fixpoint
  have hg : heightGap (S.u S.T)=0 := by
    have h := return_time_zero S.C.R ⟨(S.A,S.y),S.qmem⟩
    rw [S.C.returnGap] at h
    exact h
  have hx : (S.u S.T).1=1+S.y := by unfold heightGap at hg; linarith
  exact Prod.ext hx hy

theorem setup_lam_pos {a b : ℝ} (S : ReturnSetup a b) : 0<S.lam := by
  have hY : Sy b<Sy a := one_div_lt_one_div_of_lt (sub_pos.mpr S.aGt) (by linarith [S.bGt])
  have h1 : 0<1-(a-1)*S.y := by have h := (lt_div_iff₀ (sub_pos.mpr S.aGt)).mp (S.yBelow.trans hY); linarith
  have h2 : 0<1-(b-1)*S.y := by have h := (lt_div_iff₀ (sub_pos.mpr (S.aGt.trans S.bGt))).mp S.yBelow; linarith
  unfold ReturnSetup.lam ReturnSetup.vel ReturnSetup.z sectionPoint normalField f g
  dsimp
  have hA : 1+S.y-a*S.y=1-(a-1)*S.y := by ring
  have hB : 1+S.y-b*S.y=1-(b-1)*S.y := by ring
  rw [hA,hB,show 1+S.y-S.y-1=0 by ring,mul_zero,sub_zero]
  exact mul_pos (mul_pos S.positiveA h1) h2

theorem setup_T_mem {a b : ℝ} (S : ReturnSetup a b) : S.T∈Ioo S.C.R.lo S.C.R.hi :=
  return_time_mem S.C.R _

theorem setup_τ_mem {a b : ℝ} (S : ReturnSetup a b) (h : ℝ) (hg : (S.A,S.y+h)∈S.C.R.U) :
    S.τ h∈Ioo S.C.R.lo S.C.R.hi := by
  unfold ReturnSetup.τ
  rw [totalTime_eq S.C _ hg]
  exact return_time_mem S.C.R _

theorem setup_base_original {a b : ℝ} (S : ReturnSetup a b) (t : ℝ) (ht : t∈Icc 0 S.C.R.hi) :
    S.B.F (S.u t)=normalField a b S.A (S.u t) := S.C.fieldPath _ S.qmem t ht

theorem setup_near_original {a b : ℝ} (S : ReturnSetup a b) (h : ℝ) (hg : (S.A,S.y+h)∈S.C.R.U)
    (t : ℝ) (ht : t∈Icc 0 S.C.R.hi) :
    S.B.F (S.v h t)=normalField a b S.A (S.v h t) := S.C.fieldPath _ hg t ht

theorem setup_near_gap {a b : ℝ} (S : ReturnSetup a b) (h : ℝ) (hg : (S.A,S.y+h)∈S.C.R.U) :
    heightGap (S.v h (S.τ h))=0 := by
  have hh := return_time_zero S.C.R ⟨(S.A,S.y+h),hg⟩
  rw [S.C.returnGap] at hh
  unfold ReturnSetup.τ
  rw [totalTime_eq S.C _ hg]
  exact hh

theorem setup_flow_close {a b : ℝ} (S : ReturnSetup a b) (h t : ℝ) (ht : t∈Icc 0 S.C.R.hi) :
    ‖S.v h t-S.u t‖ ≤ Real.exp ((S.B.L:ℝ)*S.C.R.hi)*|h| := by
  have hh := flow_dist_le S.B (sectionPoint (S.y+h)) S.z t ht.1
  have hd : dist (sectionPoint (S.y+h)) S.z=|h| := by
    unfold ReturnSetup.z sectionPoint
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    dsimp
    rw [show 1+(S.y+h)-(1+S.y)=h by ring,show S.y+h-S.y=h by ring,max_self]
  rw [hd,dist_eq_norm] at hh
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 S.B.L.coe_nonneg)
  exact hh.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right he (abs_nonneg _))

theorem setup_time_shift_bound {a b : ℝ} (S : ReturnSetup a b) :
    ∃ K>0,∀ᶠ h in 𝓝 (0:ℝ),|S.τ h-S.T|≤K*|h| := by
  let F := fun t=>heightGap (S.u t)
  let D := fun t=>(S.B.F (S.u t)).1-(S.B.F (S.u t)).2
  have hD (t : ℝ) : HasDerivAt F (D t) t := by
    have hx : HasDerivAt (fun t=>(S.u t).1) (S.B.F (S.u t)).1 t := (flow_deriv S.B S.z t).fst
    have hy : HasDerivAt (fun t=>(S.u t).2) (S.B.F (S.u t)).2 t := (flow_deriv S.B S.z t).snd
    exact (hx.sub hy).sub_const 1
  have hDc : Continuous D :=
    ((S.B.lip.continuous.comp (flow_continuous_time S.B S.z)).fst).sub
      ((S.B.lip.continuous.comp (flow_continuous_time S.B S.z)).snd)
  have hT := setup_T_mem S
  have hTpos := S.C.loPos.trans hT.1
  have hDT : D S.T=S.lam := by
    unfold D ReturnSetup.lam ReturnSetup.vel
    rw [setup_base_original S _ ⟨le_of_lt hTpos,le_of_lt hT.2⟩,setup_base_return]
  have hm : 0<S.lam/2 := div_pos (setup_lam_pos S) (by norm_num)
  have hpos : S.lam/2<D S.T := by rw [hDT]; linarith [setup_lam_pos S]
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp (hDc.continuousAt (Ioi_mem_nhds hpos))
  have hτlim := setup_time_tendsto S
  have hgood := setup_good_eventually S
  let K := 2*Real.exp ((S.B.L:ℝ)*S.C.R.hi)/(S.lam/2)
  have hK : 0<K := div_pos (mul_pos (by norm_num) (Real.exp_pos _)) hm
  refine ⟨K,hK,?_⟩
  filter_upwards [hτlim.eventually (Metric.ball_mem_nhds S.T hη),hgood] with h hh hg
  have hτ := setup_τ_mem S h hg
  have hτpos := S.C.loPos.trans hτ.1
  have hnear : |S.τ h-S.T|<η := by simpa [Metric.mem_ball,Real.dist_eq] using hh
  have hlower (q : ℝ) (hq : q∈Icc (min S.T (S.τ h)) (max S.T (S.τ h))) :
      S.lam/2≤deriv F q := by
    rw [(hD q).deriv]
    apply le_of_lt
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    rw [abs_lt] at hnear
    have hq1 := hq.1
    have hq2 := hq.2
    rw [min_le_iff] at hq1
    rw [le_max_iff] at hq2
    rcases hq1 with hl|hl <;> rcases hq2 with hu|hu <;> constructor <;> linarith
  have hdist := derivative_height_lower F S.T (S.τ h) _ hm (fun q _=>by rw [(hD q).deriv]; exact hD q) hlower
  have hbase0 : F S.T=0 := by unfold F; rw [setup_base_return]; unfold ReturnSetup.z sectionPoint heightGap; ring
  rw [hbase0,sub_zero] at hdist
  have hgap := setup_near_gap S h hg
  have hLip := heightGap_lipschitz (S.u (S.τ h)) (S.v h (S.τ h))
  rw [hgap,sub_zero,dist_comm,dist_eq_norm] at hLip
  have hclose := setup_flow_close S h (S.τ h) ⟨le_of_lt hτpos,le_of_lt hτ.2⟩
  have hb := hdist.trans (hLip.trans (mul_le_mul_of_nonneg_left hclose (by norm_num)))
  rw [show K*|h| = (2*Real.exp ((S.B.L:ℝ)*S.C.R.hi)*|h|)/(S.lam/2) by unfold K; ring]
  apply (le_div_iff₀ hm).mpr
  rw [mul_comm |S.τ h-S.T|,mul_assoc]
  exact hb

#print axioms setup_time_tendsto
#print axioms setup_time_shift_bound
end
end SevenHomoclinic
