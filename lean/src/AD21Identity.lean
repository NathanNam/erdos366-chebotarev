import AC21Actual
import AB20End

namespace Erdos366.Depth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

omit [NumberField E] [IsGalois ℚ E] in
theorem flag_over (p' : Nat.Primes) :
    Transport.OverBase ((LinearEquiv.refl _ _ : Coordinates p' E m).symm) := by
  refine ⟨fun i j => if i = j then 1 else 0, fun x i => ?_⟩
  simp [apply_ite]

omit [NumberField E] [IsGalois ℚ E] in
theorem flag_rep (p' : Nat.Primes) :
    RepresentsFlag p' (LinearEquiv.refl _ _ : Coordinates p' E m) L 1 := by
  intro i j
  by_cases he : i = j
  · subst j; simp [LinearMap.toMatrix'_apply]
  · simp [LinearMap.toMatrix'_apply,he]

omit [IsGalois ℚ E] in
theorem flag_one (n : ℕ) :
    flagO E n (1 : Matrix (Fin m) (Fin m) (𝓞 E)) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  change Matrix.mulVec ((1 : Matrix (Fin m) (Fin m) (𝓞 E)).map (modO n)) x = x
  rw [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec]

theorem floor_pull {ι : Type} {u : Ultrafilter ι} {S : Series u} {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (a : Plane) (J : Probe S I X) (hf : Probe.tap a ≤ J) :
    J.pull a (fun i => AddMonoidHom.id (X i)) = J := by
  refine le_antisymm (Probe.le_iff.mpr fun _ _ hx => World.has_pull.mpr ⟨hx.mono hf,hx⟩)
    (Probe.le_iff.mpr fun _ _ hx => (World.has_pull.mp hx).2)

end
end Erdos366.Depth
