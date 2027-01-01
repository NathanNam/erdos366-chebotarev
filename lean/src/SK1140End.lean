import SK1139End
import SK1133End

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


open Finset Erdos366.Sim Erdos366.Noise
open scoped BigOperators
set_option maxHeartbeats 3900000
set_option maxRecDepth 67000
variable {Λ : Type} {I D : Λ → Type} {N : Λ → ℕ}
    [Fintype Λ] [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    {A : Type} [Fintype A] [Nonempty A]
    (a : Λ) (W : Plan692 (I a) (D a) (N a))
    (x : A → ℕ → D a → ℂ)

def half1140 := target1138 W.bs W.p x W.μ (nodeKey W.bs W.e)
    (nodeKey_injective W.bs W.e W.labels) / 2

theorem sector1140 {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ b₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ b ≥ b₀,
    ∀ {F J : Type} [Field F] (n : ℕ) (τ : F →+* ℂ) (ω : F), IsPrimitiveRoot ω m →
    ∀ (ψ : (∀ t, Fin (N t) → Fin m) → J → F)
      (z : Option (Layout1106 D N J n) → ℂ),
    z ∘ some ∘ place1076 a ∘ align1074 W ∈ torus W.ρ →
    ∀ (P : Finset Nat.Primes) [Nonempty P] (w : P → F),
      (∀ t : P, IsPrimitiveRoot (w t) (gridSize b t.val - 1)) →
    (𝔼 j : ∀ t, Fin (N t) → Fin m, 𝔼 s, 𝔼 u : I a → letters996 P b,
      (ideal1136 W.ρ W.bs W.e W.e W.p x W.μ (nodeKey W.bs W.e)
        (rotate1128 τ (phase1132 ω j (ψ j)) z ∘ some ∘ place1076 a ∘ align1074 W)
        (τ ∘ word1135 P b w ∘ u) s / 2)) ≤ half1140 a W x + ε := by
  obtain ⟨m₀,b₀,h⟩ := average1139 W.ρ W.bs W.e W.e W.p x W.μ
    (nodeKey W.bs W.e) (nodeKey_injective W.bs W.e W.labels)
    W.labels (tailKey_injective W.bs W.e W.labels) W.hp (show 0 < 2*ε by positivity)
  refine ⟨m₀,b₀,?_⟩
  intro m im hm b hb F J iF n τ ω hw ψ z hz P iP w ht
  let f := fun v : I a → ℂ => 𝔼 s, 𝔼 u : I a → letters996 P b,
    ideal1136 W.ρ W.bs W.e W.e W.p x W.μ (nodeKey W.bs W.e)
      v (τ ∘ word1135 P b w ∘ u) s
  simp only [← expect_div]
  have h₀ := (marginal1133 τ ω z a W ψ f).trans_le
    (h m hm b hb (τ ω) (primitivePlace209 hw τ) _ hz P τ w ht)
  unfold half1140
  exact (div_le_div_of_nonneg_right h₀ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.half1140
#print axioms Erdos366.Skeleton.Neutral.sector1140
