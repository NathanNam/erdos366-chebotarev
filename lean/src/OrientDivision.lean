import OrientSpecial
import OrientDiagonalRoot

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ}

variable (v : PPlace K p.val) {i j : Fin N}

theorem unit_of_same_order (x y : ℂ_[p]) (hn : x*y ≠ 0)
    (ho : ord p (x*y) = ord p x) : ‖y‖ = 1 := by
  have hx := norm_pos_iff.mpr (left_ne_zero_of_mul hn)
  have hy := norm_pos_iff.mpr (right_ne_zero_of_mul hn)
  rw [ord,ord,norm_mul,Real.log_mul hx.ne' hy.ne',
    div_left_inj' (Real.log_pos (Read366.pgt p)).ne'] at ho
  have h : Real.log ‖y‖ = 0 := by linarith
  exact (Real.exp_log hy).symm.trans (by rw [h,Real.exp_zero])

theorem branch_sum_order (i j : Fin N) (g : Aut K) (S : Finset (Aut K))
    (hn : ∀ h ∈ S, (j.val,atBranch v g) ≠ (i.val,atBranch v h)) :
    let P := Change.actual (prism p) K
    ord p (P.ev (j.val,atBranch v g) (∏ h ∈ S, P.eta (i.val,atBranch v h))) =
      ∑ h ∈ S, fullKernel v j i g h := by
  intro P
  rw [map_prod,order_product _ _ (fun h hh => P.ev_eta_ne (hn h hh))]
  simp only [fullKernel,raw_order]
  rfl

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms unit_of_same_order
#print axioms branch_sum_order
