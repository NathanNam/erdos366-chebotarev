import SK299Mask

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


open Gauss Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
variable {F B ν X : Type} [Field F] [Field B]
  (Y : Gauss.Trial F ν X) (j₀ : ∀ s, Y.idx s) (hj : ∀ s x, Y.coeff s (j₀ s) x = 1)
  (U : Finset ν) (m : ℕ)

open Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence.Tensor
set_option maxHeartbeats 8500000

local notation "U₊" => U.image (some : ν → Option ν)

/-- Each nonconstant product may have a different number of active legs.
Only the product with no active leg receives no clearing factor. -/
theorem multi299 [Finite X]
    (P : X → Y.gears.idx → MvPolynomial (Option ν ⊕ ↥U₊) F)
    (h₀ : ∀ x k, (∀ s, k s = j₀ s) → P x k = 0) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ Q : X → Y.gears.idx → MvPolynomial (Option ν) F,
      ∀ (x : X) (k : Y.gears.idx) (σ : F →+* ℂ) (z : Option ν → ℂ),
        (∀ j ∈ U₊, z j ≠ 0) →
        MvPolynomial.eval₂Hom σ z (Q x k) = (∏ j ∈ U₊, z j)^(m*count299 Y j₀ k) *
          MvPolynomial.eval₂Hom σ (Sum.elim z (fun j : ↥U₊ => (z j)⁻¹)) (P x k) := by
  let := Fintype.ofFinite (X × Y.gears.idx)
  obtain ⟨n,hn⟩ := family297 (B:=ℂ) U₊ (fun i : X × Y.gears.idx => P i.1 i.2)
  refine ⟨n,fun m hm => ?_⟩
  have h (x : X) (k : Y.gears.idx) :
      ∃ Q : MvPolynomial (Option ν) F, ∀ (σ : F →+* ℂ) (z : Option ν → ℂ),
        (∀ j ∈ U₊, z j ≠ 0) →
        MvPolynomial.eval₂Hom σ z Q = (∏ j ∈ U₊, z j)^(m*count299 Y j₀ k) *
          MvPolynomial.eval₂Hom σ (Sum.elim z (fun j : ↥U₊ => (z j)⁻¹)) (P x k) := by
    by_cases hz : count299 Y j₀ k = 0
    · exact ⟨0,fun σ z _ => by rw [h₀ x k (countZero299 Y j₀ k hz),map_zero,map_zero,mul_zero]⟩
    have he : n ≤ m * count299 Y j₀ k :=
      hm.trans (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hz))
    obtain ⟨Q,hQ⟩ := hn _ he
    exact ⟨Q (x,k),hQ (x,k)⟩
  choose Q hQ using h
  exact ⟨Q,hQ⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.multi299
