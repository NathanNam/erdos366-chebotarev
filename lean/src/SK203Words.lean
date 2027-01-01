import SK203Mgf
import SK203Clip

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


open scoped BigOperators
open Finset
variable {I J Z : Type} [Fintype I] [Fintype J] [Nonempty J] [Fintype Z] [Nonempty Z]

def radius203 (G : ℕ) (H : ℝ) := 150 * H * Real.sqrt G * Real.log G
def error203 (G : ℕ) (H : ℝ) := Real.exp 1 * H * Real.sqrt G / (G:ℝ)^150
def budget203 (G : ℕ) (H W R e : ℝ) :=
  2 * e + R * radius203 G H + (W+R) * error203 G H

omit [Nonempty Z] in
/-- A uniform additive shift can be arbitrarily large. Reindexing is
allowed to depend on all the data fixed before the sweep. -/
theorem words203 (hg : 0 < G) (hi : Fintype.card I ≤ G) {H : ℝ} (hH : 0 < H)
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H)
    (word : Z ≃ (I → J)) (d : Z → ℝ) (D : ℝ)
    (hd : ∀ z, d z = D + ∑ i, a i (word z i)) :
    let μ := 𝔼 z, d z
    let B := radius203 G H
    (𝔼 z, max (d z - (μ+B)) 0) ≤ error203 G H ∧
    (𝔼 z, max (μ-B-d z) 0) ≤ error203 G H := by
  let f : (I → J) → ℝ := fun w => ∑ i, a i (w i)
  have he : (𝔼 z, d z) = D + 𝔼 w, f w := by
    rw [Fintype.expect_equiv word d (fun w => D + f w) hd,
      Finset.expect_add_distrib,Fintype.expect_const]
  intro μ B
  have hu : μ = D + 𝔼 w, f w := he
  obtain ⟨hp,hm⟩ := tails203 I J G hg hi hH a ha
  constructor
  · refine le_trans (le_of_eq (Fintype.expect_equiv word _ _ ?_)) hp
    intro z
    change max (d z - (μ+B)) 0 = max (f (word z) - ((𝔼 w, f w)+B)) 0
    rw [hu,hd]
    congr 1
    unfold f
    ring
  · refine le_trans (le_of_eq (Fintype.expect_equiv word _ _ ?_)) hm
    intro z
    change max (μ-B-d z) 0 = max ((𝔼 w, f w)-B-f (word z)) 0
    rw [hu,hd]
    congr 1
    unfold f
    ring

/-- The inputs are the uniform endpoint estimates and the two
one-sided sweeps. The clipping errors themselves are proved. -/
theorem sweep203 (hg : 0 < G) (hi : Fintype.card I ≤ G) {H : ℝ} (hH : 0 < H)
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H)
    (word : Z ≃ (I → J)) (d : Z → ℝ) (D : ℝ)
    (hd : ∀ z, d z = D + ∑ i, a i (word z i))
    (f : (Z → ℝ) → ℝ) (w : Z → ℝ) (c : ℝ) {W R e : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hw : ∀ i, w i ≤ W) (hf : Monotone f) :
    let μ := 𝔼 i, d i
    let lo : Z → ℝ := fun _ => μ-radius203 G H
    let hi : Z → ℝ := fun _ => μ+radius203 G H
    let L := d ⊔ lo
    let T := d ⊓ hi
    let F := linear203 w c
    f lo - F lo ≤ e → F hi - f hi ≤ e →
    f L - f lo ≤ F L - F lo + R * (𝔼 i, (L i - lo i)) + e →
    f hi - f T ≤ F hi - F T + R * (𝔼 i, (hi i - T i)) + e →
    |f d - F d| ≤ budget203 G H W R e := by
  have hh := words203 hg hi hH a ha word d D hd
  exact clipped203 f w c d (e := e) hW hR hw hf hh.1 hh.2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.radius203
#print axioms Erdos366.Skeleton.Neutral.error203
#print axioms Erdos366.Skeleton.Neutral.budget203
#print axioms Erdos366.Skeleton.Neutral.words203
#print axioms Erdos366.Skeleton.Neutral.sweep203
