import SK1136End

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

variable [Nonempty A] (hb : Function.Bijective (Erdos366.Affine.label bs e))

def target1138 :=
  (∑ i, p i) + 2 * ((signals x μ key hk bs).map nodeB).sum

include hk in
theorem reference1138 (hi : Function.Injective k) (hp : ∀ i, 0 ≤ p i)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ ω : ℂ, IsPrimitiveRoot ω m → ∀ z ∈ torus ρ,
      (𝔼 j : Fin bs.length → Fin m, 𝔼 s, 𝔼 a : I → Fin 4,
        ideal1136 ρ bs e k p x μ key (phase653 hb ω j * z) (fourth ∘ a) s) <
        target1138 bs p x μ key hk + ε := by
  filter_upwards [finite657 x μ key hk p hp k hi hb he] with m hm ω hw z hz
  have h := hm ω hw ρ z hz (fun _ _ => 1) (fun _ _ => norm_one)
  rw [expect_comm]
  refine lt_of_eq_of_lt ?_ h
  refine expect_congr rfl fun s _ => ?_
  rw [expect_comm]
  simp only [observe656,one_mul,ideal1136,Function.comp_def]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.target1138
#print axioms Erdos366.Skeleton.Neutral.reference1138
