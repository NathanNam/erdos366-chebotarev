import SK1151End
import SK687End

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


open Matrix MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 1650000
set_option maxRecDepth 45000
variable {H D K F ν X : Type} [Fintype D] [DecidableEq D] [Fintype H]
    [Field K] [Field F] {N : ℕ} (W : Plan692 H D N) {φ : K →+* ℂ}
    (R : Run692 K W φ) (ι : K →+* F) (m : Edge1074 D N → ν)
    (a c : D → Fin (N+1) → X → F)

variable {B : Type} [Field B] (L₀ : Subring B) (τ : F →+* B) (z : Option ν → B)
    (hf : ∀ v, τ v ∈ L₀)
    (hz : ∀ i, (z ∘ some ∘ m ∘ align1074 W) i ∈ L₀)
    (ht : ∀ i, (1 - z none) * (z ∘ some ∘ m ∘ align1074 W) i ∈ L₀)
include hf hz ht

theorem bounded1156 (u : X) (i : D) :
    eval₂Hom τ z (ray1113 W R ι m a c u i) ∈ L₀ := by
  change (eval₂Hom τ z ∘ ray1113 W R ι m a c u) i ∈ L₀
  rw [atValue1114]
  have hb (v : Fin N → D → F) (k : ℕ) (j : D) :
      backward1057 (fun l e => τ (v l e)) k j ∈ L₀ := by
    unfold backward1057
    split
    · exact hf _
    · exact L₀.zero_mem
  exact head687 L₀ (τ.comp ι) _ (z none) W.ρ _ _ _ _ R.hp (fun v => hf (ι v)) hz ht
    (hb (fun j k => a k j.castSucc u)) (hb (fun j k => c k j.castSucc u))
    (fun k => hf _) W.e (R.B.map (τ.comp ι)) (fun k j => hf (ι (R.B k j))) R.r R.hr i

omit [Fintype H] in
theorem twist1156 (Z : Matrix D D (MvPolynomial H K))
    (hZ : ∀ i j, constantCoeff (Z i j) = 0) (i j : D) :
    eval₂Hom τ z (twist250 (placed1119 W ι m Z) i j) ∈ L₀ := by
  change ((twist250 (placed1119 W ι m Z)).map (eval₂Hom τ z)) i j ∈ L₀
  rw [value1119]
  exact gated686 L₀ (τ.comp ι) _ _ (fun v => hf (ι v)) hz ht _ (hZ i j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bounded1156
#print axioms Erdos366.Skeleton.Neutral.twist1156
