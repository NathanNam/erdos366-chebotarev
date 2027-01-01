import SK145Tuple

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G) (l k : ℕ)
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles

def topUnit (i : Fin a.A) : ℝ :=
  Fintype.card (Current d) * (Module.finrank ℚ E : ℝ) *
    Real.log ((modulus b.pr (l+k) : ℝ) / modulus b.pr l) *
    ((G:ℝ)^250 - a.floor i)

def tupleFee (j : Places d a) : ℝ :=
  a.out.mass * (topUnit d b a l k j.1 - overlap d b t p v)

/-- Real units in the extension cost, before applying the ordered
constant map. Nonempty packets are needed for the cancellation. -/
theorem tupleTotal :
    (∑ j : Places d a, tupleFee d b t p v a l k j) =
      normalizer (first d a) * (extensionLength d b a l k - overlap d b t p v) := by
  let c := (Fintype.card (Current d) : ℝ) * (Module.finrank ℚ E : ℝ) *
    Real.log ((modulus b.pr (l+k) : ℝ) / modulus b.pr l)
  let w (i : Fin a.A) := (G:ℝ)^250 - a.floor i
  have hn : (a.A : ℝ) ≠ 0 := (Nat.cast_pos.mpr a.many).ne'
  change (∑ j : Fin a.A × Fin (batch G),
    a.out.mass * (c * w j.1 - overlap d b t p v)) =
    ((a.A:ℝ) * batch G * a.out.mass) * (c * ((∑ i, w i) / a.A) - overlap d b t p v)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  field_simp

end
end Erdos366.Skeleton.Neutral
