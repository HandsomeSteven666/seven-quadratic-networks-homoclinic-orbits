import SaddleConvergence
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

/-- An optional narrower endpoint interface: a compact regular endpoint trajectory
through the focus height has scalar-height limits in both time directions.
The actual trajectory, invariance, absence of endpoints on the axes or source,
and implication from height limits to full saddle limits are verified separately. -/
def EndpointHeightLimits (a b : ℝ) : Prop :=
  ∀ Astar, EndpointData a b Astar →
    ∃ ε>0, ∃ ξ>0, ∃ u : ℝ→(ℝ×ℝ), (u 0).2=Sy b ∧ Function.Injective u ∧
      (∀ t,u t∈endpointK a b ε ξ ∧ HasDerivAt u (normalField a b Astar (u t)) t ∧
         normalField a b Astar (u t)≠0) ∧
      ∃ Ltop Lbot : ℝ, Tendsto (fun t=>(u t).2) atTop (𝓝 Ltop) ∧
         Tendsto (fun t=>(u t).2) atBot (𝓝 Lbot)

theorem endpoint_height_limits_imply_homoclinic (a b Astar ε ξ : ℝ)
    (ha : 1<a) (hb : a<b) (hA : 0<Astar) (hε : 0<ε) (hξ : 0<ξ)
    (u : ℝ→(ℝ×ℝ)) (hY : (u 0).2=Sy b)
    (hu : ∀ t,u t∈endpointK a b ε ξ ∧ HasDerivAt u (normalField a b Astar (u t)) t)
    (Ltop Lbot : ℝ) (htop : Tendsto (fun t=>(u t).2) atTop (𝓝 Ltop))
    (hbot : Tendsto (fun t=>(u t).2) atBot (𝓝 Lbot)) :
    Nonempty (PositiveHomoclinic (f a b Astar) g (Sx a) (Sy a)) := by
  let K := endpointK a b ε ξ
  have hK := endpointK_compact a b ε ξ
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℝ×ℝ)
  let R' := max 1 R
  have hRp : 0<R' := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  have hKR (z : ℝ×ℝ) (hz : z∈K) : ‖z‖≤R' := by
    have hh := hR hz
    rw [Metric.mem_closedBall,dist_zero_right] at hh
    exact hh.trans (le_max_right _ _)
  obtain ⟨G,L,C,hL,hC,hGF⟩ := bounded_cutoff_field (normalField a b Astar)
    (normalField_C1 a b Astar) R' hRp
  let B : BoundedField := ⟨G,L,C,hL,hC⟩
  have he : u=B.flow (u 0) := by
    apply flow_unique B u (B.flow (u 0))
    · intro t
      change HasDerivAt u (G (u t)) t
      rw [hGF _ (hKR _ (hu t).1)]
      exact (hu t).2
    · exact flow_deriv B _
    · simp [flow_zero]
  have hF (z : ℝ×ℝ) (hz : z∈K) : B.F z=normalField a b Astar z := hGF _ (hKR _ hz)
  have hFpos (z : ℝ×ℝ) (hz : z∈K) : B.F z=(1:ℝ) • normalField a b Astar z := by simpa using hF z hz
  have hFneg (z : ℝ×ℝ) (hz : z∈K) : B.reverse.F z=(-1:ℝ) • normalField a b Astar z := by
    change -B.F z=_
    rw [hF z hz]
    simp
  have htraj (t : ℝ) : B.flow (u 0) t∈K := by
    rw [←congrFun he t]
    exact (hu t).1
  have htop' : Tendsto (fun t=>(B.flow (u 0) t).2) atTop (𝓝 Ltop) := by
    have hh := congrFun he
    convert htop using 1
    funext t
    exact congrArg Prod.snd (hh t).symm
  have hbot' : Tendsto (fun t=>(B.reverse.flow (u 0) t).2) atTop (𝓝 Lbot) := by
    have hh := hbot.comp tendsto_neg_atTop_atBot
    convert hh using 1
    funext t
    rw [flow_reverse,←congrFun he (-t)]
    rfl
  have hTop := saddle_limit_forward_signed a b Astar ε ξ 1 (by norm_num) ha hb hA hε hξ
    B (u 0) hFpos (fun t _=>htraj t) Ltop htop'
  have hBot := saddle_limit_forward_signed a b Astar ε ξ (-1) (by norm_num) ha hb hA hε hξ
    B.reverse (u 0) hFneg (fun t _=>by rw [flow_reverse]; exact htraj (-t)) Lbot hbot'
  have huTop : Tendsto u atTop (𝓝 (Sx a,Sy a)) := by rwa [he]
  have huBot : Tendsto u atBot (𝓝 (Sx a,Sy a)) := by
    have hh := hBot.comp tendsto_neg_atBot_atTop
    convert hh using 1
    funext t
    dsimp
    rw [flow_reverse,neg_neg,←congrFun he t]
  refine ⟨⟨fun t=>(u t).1,fun t=>(u t).2,
    fun t=>hε.trans_le (hu t).1.1,fun t=>hε.trans_le (hu t).1.2.2.1,
    fun t=>(hu t).2.fst,fun t=>(hu t).2.snd,
    continuous_fst.continuousAt.tendsto.comp huTop,continuous_fst.continuousAt.tendsto.comp huBot,
    continuous_snd.continuousAt.tendsto.comp huTop,continuous_snd.continuousAt.tendsto.comp huBot,?_⟩⟩
  refine ⟨0,Or.inr ?_⟩
  change (u 0).2≠Sy a
  rw [hY]
  exact ne_of_lt (one_div_lt_one_div_of_lt (sub_pos.mpr ha) (by linarith))

theorem saddle_termination_of_height_limits (a b : ℝ) (ha : 1<a) (hb : a<b)
    (hLimits : EndpointHeightLimits a b) : SaddleTermination a b := by
  intro Astar he
  obtain ⟨ε,hε,ξ,hξ,u,hY,hi,hu,Ltop,Lbot,htop,hbot⟩ := hLimits Astar he
  have hA : 0<Astar := (one_div_pos.mpr (sub_pos.mpr hb)).trans he.1
  exact endpoint_height_limits_imply_homoclinic a b Astar ε ξ ha hb hA hε hξ u hY
    (fun t=>⟨(hu t).1,(hu t).2.1⟩) Ltop Lbot htop hbot

theorem normalized_existence_of_two_inputs
    (hPersist : ∀ a b, 1<a → a<b → CyclePersistence a b)
    (hLimits : ∀ a b, 1<a → a<b → EndpointHeightLimits a b) : NormalizedExistence :=
  normalized_existence_of_planar_inputs hopf_start_unconditional hPersist
    (fun a b ha hb=>saddle_termination_of_height_limits a b ha hb (hLimits a b ha hb))

#print axioms endpoint_height_limits_imply_homoclinic
#print axioms saddle_termination_of_height_limits
#print axioms normalized_existence_of_two_inputs
end
end SevenHomoclinic
