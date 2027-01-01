import SK1143End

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

theorem physical1144 {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ b₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ b ≥ b₀,
    ∀ {F J : Type} [Field F] (n : ℕ) (τ : F →+* ℂ) (ω : F), IsPrimitiveRoot ω m →
    ∀ (ψ : (∀ t, Fin (N t) → Fin m) → J → F)
      (z : Option (Layout1106 D N J n) → ℂ),
    z ∘ some ∘ place1076 a ∘ align1074 W ∈ torus W.ρ →
    ∀ (P : Finset Nat.Primes) [Nonempty P] (w : P → F),
      (∀ t : P, IsPrimitiveRoot (w t) (gridSize b t.val - 1)) →
    ∀ f : ∀ t, A → Fin (N t) → D t → F, rev1142 τ (f a) = x →
    (𝔼 j : ∀ t, Fin (N t) → Fin m, 𝔼 u : A × Box1143 D N (letters996 P b),
      (physical1142 W τ (f a) (word1135 P b w)
        (rotate1128 τ (phase1132 ω j (ψ j)) z ∘ some ∘ place1076 a ∘ align1074 W)
        u.1 (u.2 a) / 2)) ≤ half1140 a W x + ε := by
  obtain ⟨m₀,b₀,h⟩ := sector1140 a W x he
  refine ⟨m₀,b₀,?_⟩
  intro m im hm b hb F J iF n τ ω hw ψ z hz P iP w ht f hf
  subst x
  refine le_trans (le_of_eq ?_) (h m hm b hb n τ ω hw ψ z hz P w ht)
  refine expect_congr rfl fun j _ => ?_
  refine (product1143 τ a W f (word1135 P b w)
    (rotate1128 τ (phase1132 ω j (ψ j)) z ∘ some ∘ place1076 a ∘ align1074 W)).trans ?_
  refine expect_congr rfl fun s _ => ?_
  apply expect_congr
  · ext
    simp
  intro i _
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.physical1144
