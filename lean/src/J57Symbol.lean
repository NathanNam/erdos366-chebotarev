import J57Conj
import J57Ideal
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable {J F S κ : Type} [Fintype J] [Field F] [Field S]
variable (m : J → ℕ) (ζ : J → S)

abbrev Letter (m : J → ℕ) := ∀ j, Option (Fin (m j - 1))

def component (d : ℕ) (u : S) : Option (Fin d) → S
  | none => 1
  | some i => u ^ (i : ℕ)

def symbol (a : Letter m) := ∏ j, component (m j - 1) (ζ j) (a j)

theorem symbol_eval (f : S →+* ℂ) (a : Letter m) :
    f (symbol m ζ a) = alphabet m (f ∘ ζ) a := by
  rw [symbol,map_prod,alphabet]
  apply Finset.prod_congr rfl
  intro j _
  cases a j <;> simp [component,gridValue]

theorem symbol_norm (f : S →+* ℂ) (a : Letter m)
    (hm : ∀ j, 4 ≤ m j) (hz : ∀ j, IsPrimitiveRoot (ζ j) (m j - 1)) :
    ‖f (symbol m ζ a)‖ = 1 := by
  rw [symbol_eval,alphabet,norm_prod]
  apply Finset.prod_eq_one
  intro j _
  have h := hm j
  exact grid_unit (by omega) ((hz j).map_of_injective f.injective) (a j)

variable [Fintype κ]

omit [DecidableEq n] in
theorem signal_bound (σ : F →+* ℂ) (x : κ → ℕ → n → F) (r : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ k, ∀ j < r, ∀ i, ‖σ (x k j i)‖ + 1 ≤ H := by
  obtain ⟨c,hc⟩ := column_upper (fun p : κ × Fin r × n => ‖σ (x p.1 p.2.1 p.2.2)‖ + 1)
  exact ⟨max 1 c,le_max_left _ _,fun k j hj i =>
    (hc (k,⟨j,hj⟩,i)).trans (le_max_right _ _)⟩

def tapped (s : F →+* S) (x : ℕ → n → F) (w : ℕ → n → S) : ℕ → n → S :=
  fun j i => s (x j i) + w j i

def reflected (s : F →+* S) (c : F ≃+* F) (x : ℕ → n → F) (w : ℕ → n → S) :
    ℕ → n → S :=
  fun j i => s (c (x j i)) + (w j i)⁻¹

omit [Fintype n] [DecidableEq n] in
theorem input_vectors {σ : F →+* ℂ} {c : F ≃+* F} (hc : ∀ y, σ (c y) = star (σ y))
    (s : F →+* S) (f : S →+* ℂ) (hf : f.comp s = σ)
    (x : ℕ → n → F) (w : ℕ → n → S) (u : n → S)
    {H : ℝ} (hh : 1 ≤ H) {r : ℕ} (hx : ∀ j < r, ∀ i, ‖σ (x j i)‖ + 1 ≤ H)
    (hw : ∀ j i, ‖f (w j i)‖ = 1) (hu : ∀ i, ‖f (u i)‖ = 1) :
    let a := fun j => f ∘ tapped s x w j
    (fun j => f ∘ reflected s c x w j) = star a ∧ Inputs H a (f ∘ u) r := by
  intro a
  have hv (j : ℕ) (i : n) := noisy_unit hc s f hf (x j i) (hw j i)
  refine ⟨funext fun j => funext fun i => (hv j i).1,?_,?_⟩
  · exact fun i => (hu i).trans_le hh
  exact fun j hj i => (hv j i).2.trans (hx j hj i)
end
end Erdos366.Chain
