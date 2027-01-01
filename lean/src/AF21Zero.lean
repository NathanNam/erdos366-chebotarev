import AF21Length
import AF21Taps
import Y19StableBound

namespace Erdos366.Fibres
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet Erdos366.Layer
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {ι : Type} {r m : ℕ}

open Erdos366.Diagonal Erdos366.Primary Erdos366.Flag Erdos366.Bands
variable (pos : ι → Fin m) (τ : ι → Layer.Slot p E)

omit [IsGalois ℚ E] [NumberField E] in
theorem distinct_of_independent {V : Fin m → Fin r → E}
    (h : Independent τ (fun i => V (pos i))) : Distinct pos τ := by
  intro i j he ht
  have hij : (⟨i,ht⟩ : {k // τ k = τ j}) = ⟨j,rfl⟩ :=
    (h j).injective (congrArg V he)
  exact congrArg Subtype.val hij

/-- Spectral 8353–8358. Here the contact sum has no cross-input terms,
even if the same slot occurs on several inputs. -/
theorem zero_graph [Fintype ι] [DecidableEq ι] (q : ι → ℕ) (ht : Distinct pos τ)
    (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E) (F : Coordinates p E r)
    (hx : Function.Injective X) (ha : ∀ i, Outer X (D i)) :
    signedCost τ q F (fun i j => (graph pos X D i j : E)) 0 = total pos τ q := by
  have hb := graph_free pos X D τ ht hx ha
  have hr (i j) : Represents p (graph pos X D i j : E) (rowsOver p (graph pos X D) i j) :=
    ⟨1,graph pos X D i j,by simp,by simp,by simp [rowsOver]⟩
  rw [at_zero τ q _ F hb,integral_volume τ q _ _ (fun _ => one_ne_zero) _ hb _ hr]
  exact fibre_length pos τ _ (exact_graph pos X D F hx ha) ht q

end
end Erdos366.Fibres
