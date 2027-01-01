import SK182Stage

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.GainLink.Packet Global366.GainLink Global366.SymStep
open OAI.NumberTheory.Beal.Jets

theorem smallRange198 (p : Nat.Primes) {u : ℝ} (hu : u ∈ Erdos366.Cells.base p) (r : ℤ)
    (i : Fin (n+1))
    (hi : 0 < Orders.order n (Global366.orderAt (1 / ((p.val:ℝ)^r * u)))
      (Trace.cut 192 ((p.val:ℝ)^r * u)).toNat i.val) : ∃ a : Fin 8, r = (a.val:ℤ) := by
  have hp : 1 < (p.val:ℝ) := Read366.pgt p
  have hu' : 0 < u := one_pos.trans_le hu.1
  have hw : 0 < (p.val:ℝ)^r * u := mul_pos (zpow_pos (one_pos.trans hp) _) hu'
  have hr : 0 ≤ r := by
    by_contra! hn
    have ht : (p.val:ℝ)^r * u < 1 := calc
      _ ≤ (p.val:ℝ)^(-1:ℤ) * u :=
        mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hp.le (by omega)) hu'.le
      _ < 1 := by rw [zpow_neg_one,inv_mul_lt_iff₀ (one_pos.trans hp),mul_one]; exact hu.2
    have h1 : Global366.orderAt (1 / ((p.val:ℝ)^r * u)) = 0 := by
      by_contra h
      exact ht.not_ge ((Trace.order_support hw).mp h).1
    have h2 : Trace.cut 192 ((p.val:ℝ)^r * u) = 0 := by
      by_contra h
      exact ht.not_ge (Trace.cut_support h).1
    rw [h1,h2] at hi; simp [Orders.order,Orders.offset] at hi
  lift r to ℕ using hr
  by_cases h : r < 8
  · exact ⟨⟨r,h⟩,rfl⟩
  obtain ⟨h1,h2⟩ := enough_slots p u hu.1 r (le_of_not_gt h)
  rw [zpow_natCast,h1,h2] at hi; simp [Orders.order,Orders.offset] at hi

theorem branchAt198 (v : FinPlace E) (g : Gal(E/ℚ)) :
    branch182 v (Erdos366.SplitDigits.incl v) g =
    atBranch (p := v.resPrime) (⟨v,rfl⟩ : PPlace E v.resPrime.val) g := rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.smallRange198
#print axioms Erdos366.Skeleton.Neutral.branchAt198
