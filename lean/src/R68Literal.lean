import R68Reduction
import R68Tensor

namespace Erdos366.Rho
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

def red (Z : ScaledModel v κ) (E : Type) [Field E] (h : n ≤ N) (_ : Z.ι) :=
  (lower E v.resPrime h).toAddMonoidHom

theorem red_surj (Z : ScaledModel v κ) (E : Type) [Field E] (h : n ≤ N) :
    ∀ᶠ i in Z.U, Function.Surjective (red Z E h i) :=
  Eventually.of_forall fun _ => lower_surj E _ h

theorem on_literal (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E]
    (ρ : Down p n N d) (i : Z.ι) (x : ModO E (p^N)) :
    across Z E ρ i (overLit Z E N i x) = overLit Z E n i (red Z E ρ.le i x) := by
  obtain ⟨y,rfl⟩ := modO_surjective x
  change overMap E _ (Over.literal (t_cast Z N i) (modO (p^N) y)) =
    Over.literal (t_cast Z n i) (lower E v.resPrime ρ.le (modO (p^N) y))
  rw [lower_mod,Over.literal_modO,Over.literal_modO,overMap_right]

theorem through_literal (Z : ScaledModel v κ) (ρ : Down p n N d)
    (P : BProbe Z.series I (fun i => Over E (T Z n i))) :
    (P.pull (overLit Z E n)).pull (red Z E ρ.le) =
      (P.pull (across Z E ρ)).pull (overLit Z E N) := by
  rw [BProbe.pull_pull,BProbe.pull_pull]
  exact BProbe.pull_congr _ (Eventually.of_forall fun i x => (on_literal Z E ρ i x).symm)

def read (I : Sector) (α : (prism v.resPrime).R E)
    (h : Fits Z n (zoomed v.resPrime κ m f)) :=
  ((action Z E n m).ker α (pack E I h)).pull (overLit Z E n)

theorem read_le (Z : ScaledModel v κ) (ρ : Down p n N d)
    (I : Sector) (α : (prism v.resPrime).R E)
    (h : Fits Z n (zoomed v.resPrime κ m f))
    (h' : Fits Z N (zoomed v.resPrime κ (m+d) f)) :
    (read I α h).pull (red Z E ρ.le) ≤ read I α h' := by
  rw [read,read,through_literal Z ρ]
  exact BProbe.pull_mono _ (kernel_pull Z ρ α h h')

end
end Erdos366.Rho
