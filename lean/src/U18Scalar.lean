import U18ConjLabels
import U18ScalarBasis
import T18Source

namespace Erdos366.Embedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.Flag Erdos366.Transport
open scoped Classical
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type}

omit [IsGalois ℚ E] [NumberField E] in
/-- The independent rows all equal one, so two different active tags cannot
represent the same slot. This argument also covers empty lists. -/
theorem scalar_injective (D : Data p E ι 1) (hone : ∀ i j, D.b i j = 1) (u : ℝ) :
    Function.Injective (slots D u) := by
  intro i j hij
  let I := {k // slots D u k = slots D u j}
  let x : I := ⟨i,hij⟩
  let y : I := ⟨j,rfl⟩
  have hxy : rows D u x.val = rows D u y.val := by
    funext k
    exact (hone _ k).trans (hone _ k).symm
  have he : x = y := (free_aligned D u j).injective hxy
  exact congrArg Subtype.val he

/-- The signed cost is evaluated at zero with actual tap 1. Clearing
uses unit denominators on both sides of the shift. -/
theorem unit_pairs [Fintype ι] (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (b : ι → Fin 1 → E) (hb : Independent τ b) (hone : ∀ i j, b i j = 1)
    (hinj : Function.Injective τ) :
    signedCost τ q (LinearEquiv.refl _ _) b 0 = pairs τ q := by
  let u := fun _ : Fin 1 => (1 : Tilt p)
  have hu : ∀ j, u j ≠ 0 := fun _ => one_ne_zero
  have hz : (fun j => nu p (u j)) = 0 := funext fun _ => identity_zero p
  have hrep : ∀ i j, Represents p (b i j) (1 : (prism p).R E) := by
    intro i j
    rw [hone]
    exact ⟨1,1,Nat.coprime_one_left _,by simp,by simp⟩
  have ht := (signed_laws τ q (LinearEquiv.refl _ _) b hb).1 u hu
  rw [hz, integral_volume τ q _ u hu b hb (fun _ _ => 1) hrep] at ht
  unfold u at ht
  rw [one_corrected,scalar_pairs τ hinj] at ht
  exact ht

variable [Fintype ι]

/-- Half the ordered contact sum on the varying set of aligned tags. -/
def pairCost (D : Data p E ι 1) (u : ℝ) : ℝ :=
  letI := (aligned_finite D u).fintype
  pairs (slots D u) (orders D u)

theorem cost_pairs (D : Data p E ι 1) (hone : ∀ i j, D.b i j = 1) (u : ℝ) :
    cost D (LinearEquiv.refl _ _) 0 u = pairCost D u := by
  let := (aligned_finite D u).fintype
  have ht := unit_pairs (slots D u) (orders D u) (rows D u)
    (free_aligned D u) (fun i => hone i.val.2) (scalar_injective D hone u)
  have hz : (fun j : Fin 1 => u * (0 : Fin 1 → ℝ) j) = 0 := by ext; simp
  convert! (congrArg (signedCost (slots D u) (orders D u) (LinearEquiv.refl _ _) (rows D u)) hz).trans ht using 1
  all_goals first | rfl | (unfold pairCost; congr 1)

end
end Erdos366.Embedding
