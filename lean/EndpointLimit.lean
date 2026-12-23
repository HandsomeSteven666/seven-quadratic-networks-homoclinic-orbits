import ApproxTwoSided
import AngularPeriodic
import Mathlib.Analysis.SpecificLimits.Basic
open scoped Topology
open Set Filter Metric
namespace SevenHomoclinic
noncomputable section

def normalField (a b A : ℝ) (z : ℝ×ℝ) : ℝ×ℝ := (f a b A z.1 z.2,g z.1 z.2)
def focusPair (b : ℝ) (z : ℝ×ℝ) : ℝ×ℝ := (z.2-Sy b,z.1-Sx b-(z.2-Sy b))
def endpointK (a b ε ξ : ℝ) : Set (ℝ×ℝ) :=
  {z | ε≤z.1 ∧ z.1≤b/(a-1) ∧ ε≤z.2 ∧ z.2≤Sy a ∧ ξ≤‖focusPair b z‖}

theorem endpointK_compact (a b ε ξ : ℝ) : IsCompact (endpointK a b ε ξ) := by
  have hF : Continuous (fun z : ℝ×ℝ => ‖focusPair b z‖) := by unfold focusPair; fun_prop
  have hs : IsClosed {z : ℝ×ℝ | ξ≤‖focusPair b z‖} := isClosed_le continuous_const hF
  have hc : IsCompact (Icc (ε,ε) (b/(a-1),Sy a) : Set (ℝ×ℝ)) := isCompact_Icc
  have he : endpointK a b ε ξ = (Icc (ε,ε) (b/(a-1),Sy a) : Set (ℝ×ℝ)) ∩
      {z : ℝ×ℝ | ξ≤‖focusPair b z‖} := by
    ext z
    change (ε≤z.1 ∧ z.1≤b/(a-1) ∧ ε≤z.2 ∧ z.2≤Sy a ∧ ξ≤‖focusPair b z‖) ↔ _
    simp only [mem_inter_iff,mem_Icc,Prod.le_def,mem_setOf_eq]
    tauto
  rw [he]
  exact hc.inter_right hs

theorem normalField_C1 (a b A : ℝ) : ContDiff ℝ 1 (normalField a b A) := by
  unfold normalField f g
  fun_prop

theorem normalField_dist (a b A B : ℝ) (z : ℝ×ℝ) :
    dist (normalField a b A z) (normalField a b B z) =
      |A-B| *|(z.1-a*z.2)*(z.1-b*z.2)| := by
  rw [Prod.dist_eq]
  unfold normalField f
  simp only [dist_self,max_eq_left (dist_nonneg : 0≤dist _ _),Real.dist_eq]
  have he : A*(z.1-a*z.2)*(z.1-b*z.2)-B*(z.1-a*z.2)*(z.1-b*z.2) =
      (A-B)*((z.1-a*z.2)*(z.1-b*z.2)) := by ring
  rw [he,abs_mul,max_eq_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))]

theorem compact_endpoint_limit (a b Astar : ℝ) (ha : 1<a) (hb : a<b) (he : EndpointData a b Astar) :
    ∃ ε>0, ∃ ξ>0, ∃ u : ℝ→(ℝ×ℝ),
      (u 0).2=Sy b ∧
      ∀ t, u t∈endpointK a b ε ξ ∧ HasDerivAt u (normalField a b Astar (u t)) t := by
  classical
  obtain ⟨hAH,hAN,hbelow,hAbs,δ,hδ,ε,hε,ξ,hξ,hbounds⟩ := he
  let K := endpointK a b ε ξ
  have hK := endpointK_compact a b ε ξ
  let gap := min (δ/2) ((Astar-hopfValue a b)/2)
  have hgap : 0<gap := lt_min (by positivity) (by linarith)
  let A := fun n : ℕ => Astar-gap/((n:ℝ)+1)
  have hAz (n : ℕ) : 0<gap/((n:ℝ)+1) := by positivity
  have hAg (n : ℕ) : gap/((n:ℝ)+1)≤gap := div_le_self (le_of_lt hgap) (by linarith [(Nat.cast_nonneg n : (0:ℝ)≤(n:ℝ))])
  have hAhi (n : ℕ) : A n<Astar := by dsimp [A]; linarith [hAz n]
  have hAlo (n : ℕ) : hopfValue a b<A n := by
    have hh := min_le_right (δ/2) ((Astar-hopfValue a b)/2)
    dsimp [A]
    linarith [hAg n]
  have hAd (n : ℕ) : Astar-δ<A n := by
    have hh := min_le_left (δ/2) ((Astar-hopfValue a b)/2)
    dsimp [A]
    linarith [hAg n]
  have hAlim : Tendsto A atTop (𝓝 Astar) := by
    have hh := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul gap
    simpa [A,div_eq_mul_inv] using tendsto_const_nhds.sub hh
  choose p hnp using (fun n=>hbelow (A n) (hAlo n) (hAhi n))
  have hbound (n : ℕ) := hbounds (A n) (hAd n) (hAhi n) (p n) (hnp n)
  choose s hs using (fun n=>(hbound n).2)
  let u := fun n t => ((p n).X (s n+t),(p n).Y (s n+t))
  have huK (n : ℕ) (t : ℝ) : u n t∈K := by
    obtain ⟨hx1,hx2,hy1,hy2,hz⟩ := (hbound n).1 (s n+t)
    exact ⟨hx1,hx2,hy1,hy2,hz⟩
  have huY (n : ℕ) : (u n 0).2=Sy b := by simpa [u] using hs n
  have hud (n : ℕ) (t : ℝ) : HasDerivAt (u n) (normalField a b (A n) (u n t)) t := by
    have ht : HasDerivAt (fun q : ℝ=>s n+q) 1 t := (hasDerivAt_id t).const_add (s n)
    have hx := ((p n).dX (s n+t)).comp t ht
    have hy := ((p n).dY (s n+t)).comp t ht
    simpa [u,normalField,Function.comp_def] using hx.prod hy
  obtain ⟨z0,hz0,φ,hφ,hlim⟩ := hK.tendsto_subseq (fun n=>huK n 0)
  have hAlim' := hAlim.comp hφ.tendsto_atTop
  have hzY : z0.2=Sy b := by
    have hh := continuous_snd.continuousAt.tendsto.comp hlim
    have hh' : Tendsto (fun n : ℕ=>(u (φ n) 0).2) atTop (𝓝 (Sy b)) := by simp [huY]
    exact tendsto_nhds_unique hh hh'
  have hbdd := hK.isBounded
  obtain ⟨R,hR⟩ := hbdd.subset_closedBall (0:ℝ×ℝ)
  let R' := max 1 R
  have hRp : 0<R' := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  have hKR (z : ℝ×ℝ) (hz : z∈K) : ‖z‖≤R' := by
    have hh := hR hz
    rw [mem_closedBall,dist_zero_right] at hh
    exact hh.trans (le_max_right _ _)
  obtain ⟨G,L,C,hL,hC,hGF⟩ := bounded_cutoff_field (normalField a b Astar) (normalField_C1 a b Astar) R' hRp
  let B : BoundedField := ⟨G,L,C,hL,hC⟩
  have hc : Continuous (fun z : ℝ×ℝ=>|(z.1-a*z.2)*(z.1-b*z.2)|) := by fun_prop
  obtain ⟨zmax,hzmax,hmax⟩ := hK.exists_isMaxOn ⟨z0,hz0⟩ hc.continuousOn
  let M := |(zmax.1-a*zmax.2)*(zmax.1-b*zmax.2)|
  let err := fun n=>|A (φ n)-Astar| *M
  have herr : ∀ n t, dist (normalField a b (A (φ n)) (u (φ n) t)) (B.F (u (φ n) t))≤err n := by
    intro n t
    change dist _ (G (u (φ n) t))≤_
    rw [hGF _ (hKR _ (huK (φ n) t)),normalField_dist]
    exact mul_le_mul_of_nonneg_left (hmax (huK (φ n) t)) (abs_nonneg _)
  have heps : Tendsto err atTop (𝓝 0) := by
    have hh := (hAlim'.sub_const Astar).abs
    simpa [err,Function.comp_def] using hh.mul_const M
  have hlimall (t : ℝ) := approx_flow_tendsto B (fun n=>u (φ n))
    (fun n t=>normalField a b (A (φ n)) (u (φ n) t)) z0 err
    (fun n=>hud (φ n)) herr hlim heps t
  have hKall (t : ℝ) : B.flow z0 t∈K :=
    hK.isClosed.mem_of_tendsto (hlimall t) (Eventually.of_forall (fun n=>huK (φ n) t))
  refine ⟨ε,hε,ξ,hξ,B.flow z0,by rwa [flow_zero],?_⟩
  intro t
  refine ⟨hKall t,?_⟩
  rw [←hGF _ (hKR _ (hKall t))]
  exact flow_deriv B z0 t

#print axioms endpointK_compact
#print axioms normalField_dist
#print axioms compact_endpoint_limit
end
end SevenHomoclinic
