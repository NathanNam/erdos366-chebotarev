import SK228End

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


theorem modulusPos230 (pr : Finset Nat.Primes) (l : ℕ) : 0 < modulus pr l :=
  modulusPositive pr l

variable {C : Type} [Fintype C]

omit [IsGalois ℚ E] in
/-- At a deeper prefix all window terms cancel. The capacity increment
charges every output coordinate through the full prefix depth. -/
theorem cap230 (p : Plan d G) (j : C → Alphabet d) (pr : Finset Nat.Primes) (l k : ℕ) :
    capacity d p pr j (l+k) - capacity d p pr j l =
      Fintype.card C * (Module.finrank ℚ E : ℝ) *
        Real.log ((modulus pr (l+k) : ℝ) / modulus pr l) * (G:ℝ)^250 := by
  have hn : 0 < normalizer (restrictTo d p j) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr p.many) (batch_pos G)) p.out.mass_pos
  have hN : normalizer (restrictTo d p j) = (p.A:ℝ) * batch G * p.out.mass := rfl
  have hi (i : ℕ) : (modulus pr i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (modulusPos230 pr i)).ne'
  rw [Real.log_div (hi _) (hi _), capacity, capacity, ← sub_div, div_eq_iff hn.ne', hN]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.modulusPos230
#print axioms Erdos366.Skeleton.Neutral.cap230
