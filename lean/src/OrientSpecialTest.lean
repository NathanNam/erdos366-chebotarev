import OrientRule
import OrientMass

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
    {N : ℕ} {i j : Fin N}

/-- A single integral test element vanishing on a collection of low
branches bounds their total contact at any higher branch. -/
theorem joint_test_bound (P : Prism p K) (v : PPlace K p.val) (hij : i < j)
    (h : Aut K) (S : Finset (Aut K)) (y : P.R)
    (hy : ∀ g ∈ S, P.ev (i.val,atBranch v g) y = 0)
    (hn : P.ev (j.val,atBranch v h) y ≠ 0) :
    (∑ g ∈ S, fullRaw P j i (atBranch v h) (atBranch v g)) ≤
      ord p (P.ev (j.val,atBranch v h) y) := by
  obtain ⟨c,hc⟩ := Change.joint_zero P i.val (S.map (atBranch v).toEmbedding) y (by
    intro τ ht
    obtain ⟨g,hg,rfl⟩ := mem_map.mp ht
    exact hy g hg)
  rw [prod_map] at hc
  have he := congrArg (P.ev (j.val,atBranch v h)) hc
  rw [map_mul,map_prod] at he
  have hb : ‖P.ev (j.val,atBranch v h) y‖ ≤
      ‖∏ g ∈ S, P.ev (j.val,atBranch v h) (P.eta (i.val,atBranch v g))‖ := by
    rw [he,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one _ _)
  have hl := Real.log_le_log (norm_pos_iff.mpr hn) hb
  have hu : ord p (∏ g ∈ S, P.ev (j.val,atBranch v h) (P.eta (i.val,atBranch v g))) ≤
      ord p (P.ev (j.val,atBranch v h) y) :=
    div_le_div_of_nonneg_right (neg_le_neg hl) (Real.log_natCast_nonneg _)
  rw [order_product] at hu
  · exact le_trans (le_of_eq (sum_congr rfl fun _ _ => ite_eq_right (fun e => hij.ne' e.1))) hu
  · intro g _
    exact P.ev_eta_ne fun e => hij.ne' (Fin.ext (congrArg Prod.fst e))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms joint_test_bound
