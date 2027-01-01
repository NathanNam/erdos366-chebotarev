import SK1136End
import N57Source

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

variable [Nonempty A]

include hk in
theorem compare1137 (hi : Function.Injective k) (hp : ∀ i, 0 ≤ p i)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ z ∈ torus ρ, ∀ (P : Finset Nat.Primes) [Nonempty P]
      {F : Type} [Field F] (τ : F →+* ℂ) (w : P → F),
      (∀ j : P, IsPrimitiveRoot (w j) (gridSize b j.val - 1)) →
      (𝔼 s, 𝔼 a : I → letters996 P b,
        ideal1136 ρ bs e k p x μ key z (τ ∘ word1135 P b w ∘ a) s) ≤
        (𝔼 s, 𝔼 a : I → Fin 4, ideal1136 ρ bs e k p x μ key z (fourth ∘ a) s) + ε := by
  let l := signals x μ key hk bs
  have hv := (source_average ρ l e k p hi hp).2.2.1
  filter_upwards [source_uniform ρ l e k p hi hp he] with b hb z hz P iP F iF τ w hw
  rw [words1136 ρ bs e k p x μ key hk,observation1136 ρ bs e k p x μ key hk,hv z hz]
  have h := (abs_lt.mp (hb z hz (fun j : P => j.val) τ w hw)).2
  exact (sub_lt_iff_lt_add'.mp h).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.compare1137
