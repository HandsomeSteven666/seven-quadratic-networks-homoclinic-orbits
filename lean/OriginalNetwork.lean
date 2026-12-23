import SevenClosure
namespace SevenHomoclinic
noncomputable section

/-- Stoichiometric coefficients (b,c,d) in the order of Table 1 / Remark 34(f).
Lean's zero-based Fin index n corresponds to the paper's number n+1. -/
def stoichiometry (n : Fin 7) : ℝ×ℝ×ℝ :=
  match n with
  | 0 => (2,2,0)
  | 1 => (2,3,0)
  | 2 => (2,2,1)
  | 3 => (3,1,0)
  | 4 => (3,2,0)
  | 5 => (3,3,0)
  | 6 => (3,2,1)

theorem network_stoichiometry_exact (n : Fin 7) :
    nr n=(stoichiometry n).1-1 ∧ ns n=2-(stoichiometry n).2.2 ∧ nc n=(stoichiometry n).2.1 := by
  fin_cases n <;> norm_num [nr,ns,nc,network,stoichiometry]

def qTable (n : Fin 7) : ℝ :=
  match n with
  | 0 => 1
  | 1 => 3/2
  | 2 => 2
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 4

theorem network_q_exact (n : Fin 7) : nq n=qTable n := by
  fin_cases n <;> norm_num [nr,ns,nc,network,nq,qTable]

def physJac11 (k1 k2 x y : ℝ) := 2*k1*x-k2*y
def physJac12 (c k2 k4 x y : ℝ) := -k2*x+2*c*k4*y
def physJac21 (r k2 y : ℝ) := r*k2*y
def physJac22 (r s k2 k3 k4 x y : ℝ) := r*k2*x-k3-2*s*k4*y

def physJacTrace (r s k1 k2 k3 k4 x y : ℝ) :=
  physJac11 k1 k2 x y+physJac22 r s k2 k3 k4 x y
def physJacDet (r s c k1 k2 k3 k4 x y : ℝ) :=
  physJac11 k1 k2 x y*physJac22 r s k2 k3 k4 x y-
    physJac12 c k2 k4 x y*physJac21 r k2 y

theorem physical_saddle_data (r s c q h : ℝ) (hr : 0<r) (hs : 0<s) (hq : 1≤q)
    (hh : 1<h) (hc : r*c=q*s) :
    let a := 3*q/2
    let x := Sx a/r
    let y := 3*h*Sy a
    let k1 := 2*r*h/(3*q)
    let k4 := 1/(3*s*h)
    0<x ∧ 0<y ∧
    physF c k1 1 k4 x y=0 ∧ physG r s 1 1 k4 x y=0 ∧
    physJacTrace r s k1 1 1 k4 x y=-(h+1)*Sy a ∧
    physJacDet r s c k1 1 1 k4 x y=-h*Sy a := by
  intro a x y k1 k4
  have ha : 1<a := by unfold a; linarith
  have hq' : 0<q := by linarith
  have hh' : 0<h := by linarith
  obtain ⟨hX,hY,hX1,hXa⟩ := saddle_coords a ha
  have hx : 0<x := div_pos hX hr
  have hy : 0<y := mul_pos (mul_pos (by norm_num) hh') hY
  have hrr : r≠0 := ne_of_gt hr
  have hss : s≠0 := ne_of_gt hs
  have hqq : q≠0 := ne_of_gt hq'
  have hhh : h≠0 := ne_of_gt hh'
  have hxx : r*x=Sx a := by unfold x; field_simp
  have hyy : y/(3*h)=Sy a := by unfold y; field_simp
  have hF := rate_family_F r s c h q x y hrr hss hhh hqq hc
  have hG := rate_family_G r s h x y hss hhh
  rw [hxx,hyy] at hF hG
  change r*physF c k1 1 k4 x y=f a (3*q) (2*h/(3*q)) (Sx a) (Sy a) at hF
  change physG r s 1 1 k4 x y/(3*h)=g (Sx a) (Sy a) at hG
  have hf : physF c k1 1 k4 x y=0 := by
    unfold f at hF
    rw [hXa,sub_self,mul_zero,zero_mul] at hF
    exact (mul_eq_zero.mp hF).resolve_left hrr
  have hg : physG r s 1 1 k4 x y=0 := by
    unfold g at hG
    rw [hX1,show 1+Sy a-Sy a-1=0 by ring,mul_zero] at hG
    exact (div_eq_zero_iff.mp hG).resolve_right (by positivity)
  have h11 : physJac11 k1 1 x y= -h*Sy a := by
    unfold physJac11 k1 x y
    rw [hXa]
    unfold a
    field_simp [hrr,hqq]
    ring
  have h22 : physJac22 r s 1 1 k4 x y= -Sy a := by
    unfold physJac22 k4 x y
    rw [hX1]
    field_simp [hrr,hss,hhh]
    ring
  have h12 : physJac12 c 1 k4 x y=q/(2*r)*Sy a := by
    unfold physJac12 k4 x y
    rw [hXa]
    unfold a
    have hc' : c=q*s/r := (eq_div_iff hrr).mpr (by simpa [mul_comm] using hc)
    rw [hc']
    field_simp [hrr,hss,hhh,hqq]
    ring
  have h21 : physJac21 r 1 y=3*r*h*Sy a := by unfold physJac21 y; ring
  refine ⟨hx,hy,hf,hg,?_,?_⟩
  · unfold physJacTrace
    rw [h11,h22]
    ring
  · unfold physJacDet
    rw [h11,h22,h12,h21]
    have hident : (a-1)*Sy a=1 := by unfold Sy; field_simp [ne_of_gt (sub_pos.mpr ha)]
    have hq2 : 3*q/2=a := rfl
    calc
      _ = -h*(a-1)*(Sy a)^2 := by rw [←hq2]; field_simp [hrr]; ring
      _ = -h*Sy a := by
        rw [pow_two,←mul_assoc,show -h*(a-1)*Sy a=(-h)*((a-1)*Sy a) by ring,hident,mul_one]

theorem original_seven_networks_exact (n : Fin 7) :
    ∃ k1 k2 k3 k4 sx sy : ℝ, 0<k1 ∧ 0<k2 ∧ 0<k3 ∧ 0<k4 ∧ 0<sx ∧ 0<sy ∧
      physF (nc n) k1 k2 k4 sx sy=0 ∧ physG (nr n) (ns n) k2 k3 k4 sx sy=0 ∧
      physJacTrace (nr n) (ns n) k1 k2 k3 k4 sx sy<0 ∧
      physJacDet (nr n) (ns n) (nc n) k1 k2 k3 k4 sx sy<0 ∧
      Nonempty (PositiveHomoclinic (physF (nc n) k1 k2 k4)
        (physG (nr n) (ns n) k2 k3 k4) sx sy) := by
  obtain ⟨h,hh,hbound,hk1,hk4,horbit⟩ := seven_networks_homoclinic_unconditional n
  obtain ⟨hr,hs,_,hq⟩ := network_pos n
  obtain ⟨hx,hy,hf,hg,htr,hdet⟩ := physical_saddle_data (nr n) (ns n) (nc n) (nq n) h hr hs hq hh (network_relation n)
  have hy0 : 0<Sy (3*nq n/2) := one_div_pos.mpr (by linarith)
  refine ⟨2*nr n*h/(3*nq n),1,1,1/(3*ns n*h),Sx (3*nq n/2)/nr n,3*h*Sy (3*nq n/2),
    hk1,by norm_num,by norm_num,hk4,hx,hy,hf,hg,?_,?_,horbit⟩
  · rw [htr]
    exact mul_neg_of_neg_of_pos (by linarith) hy0
  · rw [hdet]
    exact mul_neg_of_neg_of_pos (by linarith) hy0

#print axioms network_stoichiometry_exact
#print axioms network_q_exact
#print axioms physical_saddle_data
#print axioms original_seven_networks_exact
end
end SevenHomoclinic
