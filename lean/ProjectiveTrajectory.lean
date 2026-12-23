import ProjectiveCycle
open Set Filter
open scoped Topology
namespace SevenHomoclinic
noncomputable section

def cycleXi {a b A : ℝ} (p : PositivePeriodic a b A) (t : ℝ) :=
  projXi (projQ a b) (projEps a b) (p.X t) (p.Y t)
def cycleLogY {a b A : ℝ} (p : PositivePeriodic a b A) (t : ℝ) :=
  projLogY (projQ a b) (projC a b) (p.X t)
def cycleSpeed {a b A : ℝ} (p : PositivePeriodic a b A) (t : ℝ) :=
  projSpeed a b A (p.Y t)

theorem cycle_projective_periodic {a b A : ℝ} (p : PositivePeriodic a b A) :
    Function.Periodic (cycleXi p) p.T ∧ Function.Periodic (cycleLogY p) p.T ∧
      Function.Periodic (cycleSpeed p) p.T := by
  constructor
  · intro t; unfold cycleXi; rw [p.periodicX t,p.periodicY t]
  constructor
  · intro t; unfold cycleLogY; rw [p.periodicX t]
  · intro t; unfold cycleSpeed; rw [p.periodicY t]

theorem cycle_projective_derivatives (a b A : ℝ) (ha : 1<a) (hb : a<b) (hA : 0<A)
    (p : PositivePeriodic a b A) (hn : NonconstantPeriodic p) (t : ℝ) :
    let q := projQ a b
    let e := projEps a b
    let θ := projTheta a b A
    let C := projC a b
    let ξ := cycleXi p
    let y := cycleLogY p
    let w := cycleSpeed p
    0<w t ∧
    HasDerivAt ξ (w t*(θ*C*(Real.exp (y t)-1)-lienardF e θ (ξ t))) t ∧
    HasDerivAt y (w t*(-projGamma e (ξ t))) t := by
  intro q e θ C ξ y w
  obtain ⟨hq,he,he1,hD,hC,_,_,_⟩ := proj_parameters a b ha hb
  have hX := p.positiveX t
  have hY := p.positiveY t
  have hs := periodic_strict_saddle_strip a b A ha hb hA p hn t
  have hv := proj_vector_actual a b A (p.X t) (p.Y t) ha hb hA hX hY hs
  dsimp only at hv
  have hw : 0<w t := div_pos (mul_pos (mul_pos hA (sub_pos.mpr hb)) hY) he
  refine ⟨hw,?_,?_⟩
  · have hh := (((p.dY t).const_mul (2*q)).div (p.dX t) (ne_of_gt hX)).const_sub 1
    have hh' := hh.div_const e
    have hh'' : HasDerivAt ξ ((2*q*p.Y t/(p.X t)^2*f a b A (p.X t) (p.Y t)-2*q/p.X t*g (p.X t) (p.Y t))/e) t := by
      convert hh' using 1
      field_simp [ne_of_gt hX,ne_of_gt he]
      ring
    rw [hv.1] at hh''
    exact hh''
  · have hh : HasDerivAt (fun s=>2*q/(C*p.X s))
        (-(2*q*(C*f a b A (p.X t) (p.Y t)))/(C*p.X t)^2) t := by
      convert (hasDerivAt_const t (2*q)).div ((p.dX t).const_mul C) (ne_of_gt (mul_pos hC hX)) using 1
      ring
    have hp : 0<2*q/(C*p.X t) := by positivity
    have hh' := (Real.hasDerivAt_log (ne_of_gt hp)).comp t hh
    have hh'' : HasDerivAt y (-f a b A (p.X t) (p.Y t)/p.X t) t := by
      convert hh' using 1
      field_simp [ne_of_gt hq,ne_of_gt hC,ne_of_gt hX]
      ring
    rw [hv.2] at hh''
    exact hh''

theorem divergence_projective_identity (a b A X Y : ℝ) (ha : 1<a) (hb : a<b)
    (hA : 0<A) (hX : 0<X) (hY : 0<Y) :
    nTrace a b A (X,Y) =
      -(projSpeed a b A Y)*lienardDamping (projEps a b) (projTheta a b A)
        (projXi (projQ a b) (projEps a b) X Y)+2*f a b A X Y/X+g X Y/Y := by
  have hs : a+b≠0 := by linarith
  have hd : b-a≠0 := ne_of_gt (sub_pos.mpr hb)
  unfold nTrace nJac11 nJac22 projSpeed lienardDamping projTheta projXi projEps projQ f g
  dsimp
  field_simp [hs,hd,ne_of_gt hA,ne_of_gt hX,ne_of_gt hY]
  ring

#print axioms cycle_projective_periodic
#print axioms cycle_projective_derivatives
#print axioms divergence_projective_identity
end
end SevenHomoclinic
