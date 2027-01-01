import SK657End
import SK658End
import S57TapKey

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


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

open Finset
open scoped BigOperators
variable {N : ℕ} {ω : ℂ}

open Erdos366.Change Erdos366.Noise Erdos366.Chain
variable {K : Type} {bs : List (Erdos366.Chain.Link K ι)} {e : ι → K}

variable [Fintype K] {ρ : K → ℝ} {z : K → ℂ}

open Erdos366.Head
variable {A : Type} {r : ℝ}

variable [Fintype A] [Nonempty A]

open Erdos366.Sim

variable [DecidableEq K]

theorem algebraic661 (x : A → ℕ → ι → ℂ) (μ : ℕ → ι → ℂ)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hb : Function.Bijective (Erdos366.Affine.label bs e))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {F : Type} [Field F] (τ : F →+* ℂ)
      (w η : F), IsPrimitiveRoot w N → IsPrimitiveRoot η 4 →
      ∀ (ρ : K → ℝ) (z : K → ℂ), z ∈ torus ρ →
      ∀ u : A → K → ℂ, (∀ s j, ‖u s j‖ = 1) →
      (𝔼 s : A, 𝔼 c : K → Fin 4, 𝔼 q : Fin bs.length → Fin N,
        score655 (Erdos366.Head.state ρ (tail p) bs e μ
          (phase653 hb (τ w) q * z)
          (fun j => x s j + (fun i => u s i * τ (η^(c i).val)) ∘ nodeKey bs e j)
          ((fun i => u s i * τ (η^(c i).val)) ∘ e))) <
        ((∑ i, p i) + 2 * ((signals x μ (nodeKey bs e)
          (nodeKey_injective bs e hb) bs).map nodeB).sum) + ε := by
  have hi := tailKey_injective bs e hb
  have hk := nodeKey_injective bs e hb
  filter_upwards [finite657 x μ (nodeKey bs e) hk p hp e hi hb he] with N hN
  intro F _ τ w η hw hη ρ z hz u hu
  refine lt_of_eq_of_lt ?_ (hN (τ w) (primitivePlace209 hw τ) ρ z hz u hu)
  refine expect_congr rfl fun s _ => ?_
  exact place658 hη τ (fun a : K → ℂ => 𝔼 q : Fin bs.length → Fin N,
    score655 (Erdos366.Head.state ρ (tail p) bs e μ
      (phase653 hb (τ w) q * z)
      (fun j => x s j + (fun i => u s i * a i) ∘ nodeKey bs e j)
      ((fun i => u s i * a i) ∘ e)))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.algebraic661
