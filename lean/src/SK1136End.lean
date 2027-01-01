import SK1135End
import SK657End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Noise Erdos366.Head Erdos366.Chain Finset
open scoped BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 52000
variable {I D A : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype A] (ρ : I → ℝ) (bs : List (Link I D)) (e k : D → I) (p : D → ℝ)
    (x : A → ℕ → D → ℂ) (μ : ℕ → D → ℂ) (key : ℕ → D → I)
    (hk : ∀ j, Function.Injective (key j))

theorem expect1136 {J : Type} [Fintype J] (f : J → ℝ) : (𝔼 j, f j) = rmean f := by
  rw [Fintype.expect_eq_sum_div_card,rmean,div_eq_inv_mul]

def ideal1136 (z w : I → ℂ) (s : A) :=
  score655 (state ρ (tail p) bs e μ z (fun j => x s j + w ∘ key j) (w ∘ k))

theorem observation1136 {B : Type} [Fintype B] (v : B → ℂ) (z : I → ℂ) :
    (𝔼 s, 𝔼 a : I → B, ideal1136 ρ bs e k p x μ key z (v ∘ a) s) =
      observation ρ (signals x μ key hk bs) e k p v z := by
  simp only [expect1136,observation,Erdos366.Noise.average]
  apply congrArg rmean
  funext s
  apply congrArg rmean
  funext a
  exact signal_energy x μ key hk ρ bs s (v ∘ a) (tail p) e k z

theorem words1136 (P : Finset Nat.Primes) (b : ℕ) {F : Type} [Field F]
    (w : P → F) (τ : F →+* ℂ) (z : I → ℂ) :
    (𝔼 s, 𝔼 a : I → letters996 P b,
      ideal1136 ρ bs e k p x μ key z (τ ∘ word1135 P b w ∘ a) s) =
      observation ρ (signals x μ key hk bs) e k p
        (alphabet (gridSize b ∘ Subtype.val) (τ ∘ w)) z := by
  rw [← observation1136]
  refine expect_congr rfl fun s _ => ?_
  symm
  refine Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl I) (match1135 P b)) _ _ fun a => ?_
  have he : τ ∘ word1135 P b w ∘ Equiv.arrowCongr (Equiv.refl I) (match1135 P b) a =
      alphabet (gridSize b ∘ Subtype.val) (τ ∘ w) ∘ a :=
    funext fun i => read1135 P b w τ (a i)
  rw [he]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.expect1136
#print axioms Erdos366.Skeleton.Neutral.ideal1136
#print axioms Erdos366.Skeleton.Neutral.observation1136
#print axioms Erdos366.Skeleton.Neutral.words1136
