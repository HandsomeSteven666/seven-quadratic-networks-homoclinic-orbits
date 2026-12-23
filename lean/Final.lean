import PhysicalSaddleAudit
namespace SevenHomoclinic
noncomputable section

/-- Formal resolution of the seven-network existence question in
Banaji–Boros–Hofbauer (2024), Remark 34(f). In the positive rate family
(k1,k2,k3,k4)=(2 r h/(3 q),1,1,1/(3 s h)), a positive saddle homoclinic
orbit occurs at an endpoint of a family of nonconstant positive periodic
orbits. This theorem gives the same physical rates and saddle for all its
conjuncts; it makes no claim of transversality, uniqueness, or global
classification. -/
theorem remark34f (n : Fin 7) :
    ∃ h : ℝ, 1<h ∧ h≤(Real.sqrt (3*nq n)+Real.sqrt (3*nq n-1))^2 ∧
      (∀ h',1<h'→h'<h→physicalCycle (nr n) (ns n) (nc n) h' (nq n)) ∧
      ¬physicalCycle (nr n) (ns n) (nc n) h (nq n) ∧
      let k1 := 2*nr n*h/(3*nq n)
      let k4 := 1/(3*ns n*h)
      let sx := Sx (3*nq n/2)/nr n
      let sy := 3*h*Sy (3*nq n/2)
      0<k1 ∧ 0<k4 ∧ 0<sx ∧ 0<sy ∧
      physF (nc n) k1 1 k4 sx sy=0 ∧ physG (nr n) (ns n) 1 1 k4 sx sy=0 ∧
      physJacTrace (nr n) (ns n) k1 1 1 k4 sx sy<0 ∧
      physJacDet (nr n) (ns n) (nc n) k1 1 1 k4 sx sy<0 ∧
      Nonempty (PositiveHomoclinic (physF (nc n) k1 1 k4)
        (physG (nr n) (ns n) 1 1 k4) sx sy) := by
  obtain ⟨h,hh,hbound,hcycle,hno,horbit⟩ := original_seven_homoclinic_endpoint n
  obtain ⟨hr,hs,_,hq⟩ := network_pos n
  obtain ⟨hx,hy,hf,hg,htr,hdet⟩ := physical_saddle_data (nr n) (ns n) (nc n) (nq n) h hr hs hq hh (network_relation n)
  have hq' : 0<nq n := by linarith
  have hh' : 0<h := by linarith
  have hy0 : 0<Sy (3*nq n/2) := one_div_pos.mpr (by linarith)
  refine ⟨h,hh,hbound,hcycle,hno,?_,?_,hx,hy,hf,hg,?_,?_,horbit⟩
  · positivity
  · positivity
  · rw [htr]
    exact mul_neg_of_neg_of_pos (by linarith) hy0
  · rw [hdet]
    exact mul_neg_of_neg_of_pos (by linarith) hy0

#print axioms remark34f
end
end SevenHomoclinic
