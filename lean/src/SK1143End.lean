import SK1142End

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
set_option maxHeartbeats 2600000
set_option maxRecDepth 62000
variable {Λ : Type} {I D : Λ → Type} {N : Λ → ℕ}
    [Fintype Λ] [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    [∀ a, Fintype (I a)]
    {A B F : Type} [Field F] [Fintype A] [Fintype B] [Nonempty B] (τ : F →+* ℂ)
    (a : Λ) (W : Plan692 (I a) (D a) (N a))
    (f : ∀ t, A → Fin (N t) → D t → F) (w : B → F)

abbrev Box1143 (D : Λ → Type) (N : Λ → ℕ) (B : Type) :=
  ∀ t, D t → Fin (N t+1) → B

def samples1143 (t : Λ) (i : D t) (j : Fin (N t+1)) (u : A × Box1143 D N B) :=
  filled1142 (f t) w u.1 (u.2 t) i j

theorem product1143 (z : I a → ℂ) :
    (𝔼 u : A × Box1143 D N B,
      (physical1142 W τ (f a) w z u.1 (u.2 a) / 2)) =
    𝔼 s, 𝔼 c : I a → B, (ideal1136 W.ρ W.bs W.e W.e W.p (rev1142 τ (f a))
      W.μ (nodeKey W.bs W.e) z (τ ∘ w ∘ c) s / 2) := by
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun s _ => ?_
  refine (expect_pi_eval (X:=fun t => D t → Fin (N t+1) → B) a
    (fun v => physical1142 W τ (f a) w z s v / 2)).trans ?_
  symm
  refine Fintype.expect_equiv (page1141 W) _ _ fun c => ?_
  rw [exact1142]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Box1143
#print axioms Erdos366.Skeleton.Neutral.samples1143
#print axioms Erdos366.Skeleton.Neutral.product1143
