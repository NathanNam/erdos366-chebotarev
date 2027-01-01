import AG21Match
import AG21Basis

namespace Erdos366.BlockFlag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
open Erdos366.Primary Erdos366.Fibres Erdos366.Depth
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {m k r : ℕ}

open Erdos366.Transport
variable (π : Layout m k r)

omit [NumberField E] in
theorem local_represents (B : Mat k (Local p E)) (hB : IsUnit B) (M : Mat k (𝓞 E))
    {s L : ℕ} (hm : Matches s B M) (hl : L ≤ s) :
    RepresentsFlag p (coordinates π (coeff p E) B hB) L (block π M) := by
  have h := match_block π _ _ (match_lower B M hm hl)
  intro i j
  rw [basis_entries,Matrix.map_apply]
  exact represents_coefficient _ _ (match_entry _ _ h i j)

omit [NumberField E] in
theorem full_represents (p : Nat.Primes) (B : Mat k (𝓞 E)) (hB : IsUnit B) (L : ℕ) :
    RepresentsFlag p (coordinates π ((prism p).const E) B hB) L (block π B) := by
  intro i j
  rw [basis_entries,Matrix.map_apply,sub_self]
  exact dvd_zero _

/- Matching coefficients are a literal inverse basis after reduction.
No descent from divisibility in the period ring is used. -/
omit [NumberField E] in
theorem reduced_basis (B : Mat k (Local p E)) (hB : IsUnit B) (M : Mat k (𝓞 E))
    {s : ℕ} (hm : Matches s B M) :
    LinearMap.toMatrix' (coordinates π (residue p E s) B hB).symm.toLinearMap =
      (block π M).map (modO (p.val^s)) := by
  rw [basis_entries]
  exact (match_block π B M hm).symm

end
end Erdos366.BlockFlag
