import AG21Matrix
import AG21Compatible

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

variable (π : Layout m k r) {s L : ℕ}
    (B : Mat k (Local p E)) (M : Mat k (𝓞 E))

def Matches (s : ℕ) (B : Mat k (Local p E)) (M : Mat k (𝓞 E)) : Prop :=
  M.map (modO (p.val^s)) = B.map (residue p E s)

omit [NumberField E] in
theorem lift_exists (s : ℕ) : ∃ M, Matches s B M := by
  choose f hf using fun i j => modO_surjective (residue p E s (B i j))
  exact ⟨Matrix.of f, Matrix.ext fun i j => hf i j⟩

omit [NumberField E] in
theorem match_entry (h : Matches s B M) (i j : Fin k) :
    modO (p.val^s) (M i j) = residue p E s (B i j) :=
  congrFun (congrFun (show M.map _ = B.map _ from h) i) j

omit [NumberField E] in
theorem match_lower (h : Matches s B M) (hl : L ≤ s) : Matches L B M := by
  apply Matrix.ext
  intro i j
  have he := congrArg (reduce (pow_dvd_pow p.val hl)) (match_entry B M h i j)
  rw [reduce_modO,lower_residue hl] at he
  exact he

omit [NumberField E] in
theorem match_block (h : Matches s B M) : Matches s (block π B) (block π M) := by
  unfold Matches at *
  rw [block_map,block_map,h]

omit [NumberField E] in
theorem match_unit (hB : IsUnit B) (h : Matches s B M) :
    IsUnit (M.map (modO (p.val^s))) := by
  unfold Matches at h
  rw [h]
  exact hB.map (residue p E s).mapMatrix

end
end Erdos366.BlockFlag
