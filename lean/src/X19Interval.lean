import X19Cap
import X19Master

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

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
    {r : Type} [Fintype r]

variable {s : Type} [Fintype s] {p : Nat.Primes} {z : Tilt p} {n : ℕ}
    {B : Coeff u (prism p).A X} {F : BProbe L I X} {w : ℝ}
    (H : Drop.Model B F z n w)

/-- All readings still lie under the same product master. -/
theorem rows_below {δ : Type} (C : δ → Matrix s s (prism p).A)
    (A : δ → Matrix s r (prism p).A) (M : Matrix r r (prism p).A)
    (b : Plane) (rows : List δ) :
    addRows H C A b (matrixCut H M b) rows ≤ (copies r F).raw.shift b := by
  obtain ⟨_,ht,hh,_⟩ := fold_spec H C A (fg_range (redMatrix p z n M)) b rows
  rw [matrixCut,hh,moved]
  exact Probe.shift_le_shift_iff.mpr (BProbe.raw_mono (cut_le H ht))



open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}

variable (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E] (n : ℕ)

theorem master_back (m : ℕ) {I₀ : Sector} (P : BProbe Z.series I₀ (T Z n)) (b : Plane) :
    ((copies (Fin m × Over.Ix E) P).raw.shift b).pull b (expand Z E n m) =
      (copies (Fin m) (multi Z E P)).raw.shift b := by
  rw [pull_shift_zero,← BProbe.raw_pull]
  exact congrArg (fun Q : BProbe Z.series I₀ (V (Fin m) (tensorRing E (T Z n))) => Q.raw.shift b)
    (expand_master Z E n (fun _ : Fin m => P))

end
end Erdos366.Diagonal
