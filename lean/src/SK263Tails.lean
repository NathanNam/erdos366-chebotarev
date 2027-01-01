import SK203Words
import SK245Level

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


open Finset
open scoped BigOperators

omit [IsGalois ℚ E] in
/-- Each row has the same depth on every column, so duplicating the
rows across a nonempty alphabet preserves both normalized tails. -/
theorem tails263 {I J C : Type} [Fintype I] [Fintype J] [Nonempty J]
    [Fintype C] [Nonempty C] (r : Readings E C G) (hg : 0 < G)
    (hi : Fintype.card I ≤ G) {H : ℝ} (hH : 0 < H)
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H)
    (word : Fin r.A ≃ (I → J)) (D : ℝ)
    (hd : ∀ z, r.floor z = D + ∑ i, a i (word z i)) (u : ℝ) :
    let d := depth245 r u
    let μ := 𝔼 z, d z
    let B := radius203 G H
    (𝔼 z, max (d z - (μ+B)) 0) ≤ error203 G H ∧
    (𝔼 z, max (μ-B-d z) 0) ≤ error203 G H := by
  have hs (z : Fin r.A) : r.floor z + u = (D+u) + ∑ i, a i (word z i) := by
    rw [hd,add_right_comm]
  have h := words203 hg hi hH a ha word (fun z => r.floor z + u) (D+u) hs
  simpa only [depth245,← univ_product_univ,expect_product,Fintype.expect_const] using h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tails263
