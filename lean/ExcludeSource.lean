import UniformSource
open scoped Topology
open Set Filter
namespace SevenHomoclinic
noncomputable section

def focusU (b : ℝ) (X Y : ℝ→ℝ) (t : ℝ) := Y t-Sy b
def focusV (b : ℝ) (X Y : ℝ→ℝ) (t : ℝ) := X t-Sx b-focusU b X Y t
def focusZ (b : ℝ) (X Y : ℝ→ℝ) (t : ℝ) : ℝ×ℝ :=
  (focusU b X Y t,focusV b X Y t)

theorem focusLyap_derivative (a b A0 A : ℝ) (hb : 1<b)
    (p : PositivePeriodic a b A) (t : ℝ) :
    HasDerivAt (fun z=>sourceForm (A0*(b-a)*(b-1)) (A0*(b-a)-1)
      (focusU b p.X p.Y z) (focusV b p.X p.Y z))
      (scaledSource a b A0 (focusZ b p.X p.Y t) (1,A)) t := by
  let H := A0*(b-a)*(b-1)
  let D := A0*(b-a)-1
  let e := sourceEps H D
  let u := focusU b p.X p.Y
  let v := focusV b p.X p.Y
  have hu : HasDerivAt u (g (p.X t) (p.Y t)) t := (p.dY t).sub_const _
  have hv : HasDerivAt v (f a b A (p.X t) (p.Y t)-g (p.X t) (p.Y t)) t :=
    ((p.dX t).sub_const _).sub hu
  have hh := (((hu.pow 2).const_mul H).add (hv.pow 2)).sub ((hu.mul hv).const_mul e)
  have hx : Sx b+u t+v t=p.X t := by dsimp [u,v,focusU,focusV]; ring
  have hy : Sy b+u t=p.Y t := by unfold u focusU; ring
  obtain ⟨h1,h2⟩ := focus_chart a b A (u t) (v t) hb
  rw [hx,hy] at h1 h2
  convert hh using 1
  · funext z
    unfold sourceForm
    dsimp [H,D,e,u,v]
    ring
  · change scaledSource a b A0 (u t,v t) (1,A) = _
    rw [h2,h1]
    unfold scaledSource
    dsimp [H,D,e]
    ring

theorem source_small_sublevel_contained (H D η : ℝ) (hH : 0<H) (hD : 0<D) (hη : 0<η)
    (z : ℝ×ℝ) (hz : sourceForm H D z.1 z.2 < min H 1 * η^2/4) :
    ‖z‖<η := by
  have hl := source_form_coercive H D z.1 z.2 hH hD
  have hminH : min H 1≤H := min_le_left _ _
  have hmin1 : min H 1≤1 := min_le_right _ _
  have hηH := mul_le_mul_of_nonneg_right hminH (sq_nonneg η)
  have hη1 := mul_le_mul_of_nonneg_right hmin1 (sq_nonneg η)
  have hineq : (H*z.1^2+z.2^2)/2 < min H 1 * η^2/4 := lt_of_le_of_lt hl hz
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
  constructor
  · by_contra! h
    have hs : η^2≤z.1^2 := sq_le_sq.mpr (by rwa [abs_of_pos hη])
    have hm := mul_le_mul_of_nonneg_left hs (le_of_lt hH)
    have hepos : 0<H*η^2 := mul_pos hH (sq_pos_of_pos hη)
    linarith [sq_nonneg z.2]
  · by_contra! h
    have hs : η^2≤z.2^2 := sq_le_sq.mpr (by rwa [abs_of_pos hη])
    have hm : 0≤H*z.1^2 := mul_nonneg (le_of_lt hH) (sq_nonneg _)
    linarith [sq_pos_of_pos hη]

theorem uniform_source_exclusion (a b A0 : ℝ) (ha : 1<a) (hb : a<b)
    (h0 : 1<A0*(b-a)) :
    ∃ η>0, ∃ ξ>0, ∀ A, 0<A → |A-A0|<η →
      ∀ p : PositivePeriodic a b A, NonconstantPeriodic p →
      ∀ t, ξ≤‖focusZ b p.X p.Y t‖ := by
  let H := A0*(b-a)*(b-1)
  let D := A0*(b-a)-1
  have hH : 0<H := mul_pos (by linarith) (sub_pos.mpr (lt_trans ha hb))
  have hD : 0<D := sub_pos.mpr h0
  obtain ⟨η,hη,hout⟩ := uniform_source_derivative a b A0 ha hb h0
  let lam := min H 1 * η^2/4
  have hlam : 0<lam := by dsimp [lam]; exact div_pos (mul_pos (lt_min hH (by norm_num)) (sq_pos_of_pos hη)) (by norm_num)
  let L := fun z : ℝ×ℝ => sourceForm H D z.1 z.2
  have hLc : Continuous L := by unfold L sourceForm; fun_prop
  have hL0 : L 0=0 := by unfold L sourceForm; simp
  have hball0 : {z | L z<lam}∈𝓝 (0:ℝ×ℝ) :=
    hLc.continuousAt (Iio_mem_nhds (by rwa [hL0]))
  obtain ⟨ξ,hξ,hball⟩ := Metric.mem_nhds_iff.mp hball0
  refine ⟨η,hη,ξ,hξ,?_⟩
  intro A hA hAnear p hp t
  classical
  by_contra! ht
  have hXc : Continuous p.X := continuous_iff_continuousAt.mpr (fun t=>(p.dX t).continuousAt)
  have hYc : Continuous p.Y := continuous_iff_continuousAt.mpr (fun t=>(p.dY t).continuousAt)
  let B := fun t => L (focusZ b p.X p.Y t)
  have hBc : Continuous B := by simp only [B,focusZ,focusU,focusV]; fun_prop
  have hBp : Function.Periodic B p.T := by
    intro z
    simp only [B,focusZ,focusU,focusV]
    rw [p.periodicX z,p.periodicY z]
  obtain ⟨s,hs⟩ := periodic_min_exists B p.T p.posT hBp hBc
  have ht' : focusZ b p.X p.Y t∈Metric.ball (0:ℝ×ℝ) ξ := by
    rwa [Metric.mem_ball,dist_zero_right]
  have hLt : B t<lam := hball ht'
  have hLs := (hs t).trans_lt hLt
  have hzsmall : ‖focusZ b p.X p.Y s‖<η :=
    source_small_sublevel_contained H D η hH hD hη _ hLs
  have hzne : focusZ b p.X p.Y s≠0 := by
    intro hz
    have hU : focusU b p.X p.Y s=0 := congrArg Prod.fst hz
    have hV : focusV b p.X p.Y s=0 := congrArg Prod.snd hz
    have hy : p.Y s=Sy b := by unfold focusU at hU; linarith
    have hx : p.X s=Sx b := by unfold focusV at hV; linarith
    have hEq := (equilibria a b A (p.X s) (p.Y s) ha hb hA (p.positiveY s)).mpr
      (Or.inr ⟨hx,hy⟩)
    exact (periodic_never_hits_equilibrium a b A p hp s).elim
      (fun h=>h hEq.1) (fun h=>h hEq.2)
  have hpos := hout A (focusZ b p.X p.Y s) hAnear hzsmall hzne
  have hlocal : IsLocalMin B s := (isMinOn_univ_iff.mpr hs).isLocalMin (by simp)
  have hd := (focusLyap_derivative a b A0 A (lt_trans ha hb) p s).deriv
  have hzero : deriv B s=0 := hlocal.deriv_eq_zero
  have hd' : deriv B s=scaledSource a b A0 (focusZ b p.X p.Y s) (1,A) := hd
  linarith

#print axioms focusLyap_derivative
#print axioms source_small_sublevel_contained
#print axioms uniform_source_exclusion
end
end SevenHomoclinic

