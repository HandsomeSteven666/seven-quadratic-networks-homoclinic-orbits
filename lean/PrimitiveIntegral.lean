import HorizontalVelocity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
open Set Filter MeasureTheory
namespace SevenHomoclinic
noncomputable section

theorem primitive_period_divides {a b A : ℝ} (p : PositivePeriodic a b A) (T D : ℝ)
    (hT : 0<T) (hd : 0<D) (hp : Function.Periodic (cycleVec p) T)
    (hD : Function.Periodic (cycleVec p) D) (hi : Set.InjOn (cycleVec p) (Ico 0 T)) :
    ∃ n : ℤ,0<n ∧ D=n • T := by
  let n := ⌊D/T⌋
  let r := Int.fract (D/T)*T
  have hr : r∈Ico (0:ℝ) T := Int.fract_div_mul_self_mem_Ico T D hT
  have he : r+n • T=D := Int.fract_div_mul_self_add_zsmul_eq T D hT.ne'
  have hEq : cycleVec p r=cycleVec p 0 := by
    have hh := (hp.zsmul n) r
    rw [he] at hh
    have hd0 : cycleVec p D=cycleVec p 0 := by simpa using hD 0
    exact hh.symm.trans hd0
  have hr0 : r=0 := hi hr ⟨le_rfl,hT⟩ hEq
  rw [hr0,zero_add] at he
  have hn : 0<n := by
    have hh : 0<(n:ℝ)*T := by rwa [←zsmul_eq_mul,he]
    exact_mod_cast (mul_pos_iff.mp hh).resolve_right (by intro h; linarith [h.2]) |>.1
  exact ⟨n,hn,he.symm⟩

theorem shifted_cycle_integral_multiple {a b A : ℝ} (p : PositivePeriodic a b A)
    (s T : ℝ) (hT : 0<T) (hp : Function.Periodic (cycleVec (cycleShift p s)) T)
    (hi : Set.InjOn (cycleVec (cycleShift p s)) (Ico 0 T))
    (F : ℝ×ℝ→ℝ) (hF : Continuous F) :
    ∃ n : ℤ,0<n ∧
      (∫ t in (0:ℝ)..p.T,F (cycleVec p t)) =
        (n:ℝ)*(∫ t in (0:ℝ)..T,F (cycleVec (cycleShift p s) t)) := by
  let q := cycleShift p s
  obtain ⟨n,hn,hD⟩ := primitive_period_divides q T q.T hT q.posT hp (cycle_vec_periodic q) hi
  let f := fun t=>F (cycleVec q t)
  have hfp : Function.Periodic f T := fun t=>congrArg F (hp t)
  have hfc : Continuous f := hF.comp (cycle_vec_cont q)
  have hh := hfp.intervalIntegral_add_zsmul_eq n 0 (fun t u=>hfc.intervalIntegrable _ _)
  rw [zero_add,zero_add,←hD] at hh
  have hp' : Function.Periodic (fun t=>F (cycleVec p t)) p.T := fun t=>congrArg F (cycle_vec_periodic p t)
  have he := hp'.intervalIntegral_add_eq 0 s
  rw [zero_add] at he
  have hshift : (∫ t in (0:ℝ)..p.T,F (cycleVec q t))=∫ t in s..s+p.T,F (cycleVec p t) := by
    change (∫ t in (0:ℝ)..p.T,F (cycleVec p (s+t)))=_
    rw [show (fun t=>F (cycleVec p (s+t)))=(fun t=>F (cycleVec p (t+s))) by funext t; rw [add_comm]]
    have hh := intervalIntegral.integral_comp_add_right (f:=fun t=>F (cycleVec p t)) (a:=0) (b:=p.T) s
    simpa [add_comm p.T s] using hh
  refine ⟨n,hn,?_⟩
  rw [he,←hshift]
  simpa [q,f,zsmul_eq_mul] using hh

#print axioms primitive_period_divides
#print axioms shifted_cycle_integral_multiple
end
end SevenHomoclinic
