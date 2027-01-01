import X19Actions

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}

variable (Z : ScaledModel v κ) {E : Type} [Field E] [NumberField E] (n d : ℕ)

local notation "p" => v.resPrime.val

/-- Coordinatewise inclusion of the literal input. -/
def literalVec (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E]
    (n m : ℕ) (i : Z.ι) :
    (Fin m → ModO E (p^n)) →+ V (Fin m) (tensorRing E (T Z n)) i where
  toFun y j := overLit Z E n i (y j)
  map_zero' := funext fun _ => map_zero (overLit Z E n i)
  map_add' y z := funext fun j => map_add (overLit Z E n i) (y j) (z j)

variable {m : ℕ}

theorem literal_row (a : Fin m → 𝓞 E) :
    ∀ᶠ i in Z.U, ∀ y : Fin m → ModO E (p^n),
      readRow Z n d (fun j => (prism v.resPrime).const E (a j)) i (literalVec Z E n m i y) =
        overLit Z E n i (∑ j, modO (p^n) (a j) * y j) := by
  have hc (j : Fin m) : ∀ᶠ i in Z.U,
      (action Z E n d).rep ((prism v.resPrime).const E (a j)) i =
        overLit Z E n i (modO (p^n) (a j)) :=
    integer_action Z E n d (a j)
  filter_upwards [eventually_all.mpr hc] with i hi y
  let φ : ModO E (p^n) →+* Over E (T Z n i) := Over.literal (t_cast Z n i)
  change ∑ j, (action Z E n d).rep ((prism v.resPrime).const E (a j)) i * φ (y j) =
      φ (∑ j, modO (p^n) (a j) * y j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    (congrArg (· * φ (y j)) (hi j)).trans (map_mul φ (modO (p^n) (a j)) (y j)).symm

theorem literal_read (P : ℕ) (a : Fin m → 𝓞 E) :
    ∀ᶠ i in Z.U, ∀ y : Fin m → ModO E (p^n),
      scaledRead Z n d P (fun j => (prism v.resPrime).const E (a j)) i
        (literalVec Z E n m i y) =
        overLit Z E n i (P • (∑ j, modO (p^n) (a j) * y j)) := by
  filter_upwards [literal_row Z n d a] with i hi y
  rw [scaledRead,AddMonoidHom.smul_apply,hi,map_nsmul]

theorem literal_forward (F : Coordinates v.resPrime E m) (M : Matrix (Fin m) (Fin m) (𝓞 E))
    (hM : LinearMap.toMatrix' F.symm.toLinearMap = M.map ((prism v.resPrime).const E)) :
    ∀ᶠ i in Z.U, ∀ y : Fin m → ModO E (p^n),
      forward Z n d F i (literalVec Z E n m i y) =
        literalVec Z E n m i ((M.map (modO (p^n))).mulVec y) := by
  filter_upwards [eventually_all.mpr (fun j => literal_row Z n d (M j))] with i hi y
  rw [forward,hM]
  exact funext fun j => hi j y

end
end Erdos366.Diagonal
