import SK1557Product
import SK1557Data
import SK1551Current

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


open Finset Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000

section
variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (i : Move1493Wide d G cap)
    (z : Fin q.p.A × Fin (Count d)) (F : ℝ)

omit [IsGalois ℚ E] in
theorem factorEntry1557 (hm : ∀ a b, q.p.mix a b =
      ∏ k, grid1498Wide d t k (q.word a k) (q.word b k))
    (x : Fin q.p.A × Alphabet d) :
    coefficient1551 d p₀ t q i z x = ∏ k, matrix1557 d t i k
      (row1557 d p₀ t q z k) (col1557 d p₀ t q x k) := by
  have edge (r : Fin (G-1)) :
      grid1498Wide d t r = reorder1498 d (matrix1557 d t i (.inl r)) := by
    cases h : t.reverse[r.val]? with
    | none => simp [grid1498Wide,past1497,matrix1557,h,orderIdentity1498]
    | some m => simp [grid1498Wide,past1497,matrix1557,h]
  rw [coefficient1551,hm]
  unfold slots1557
  rw [Fintype.prod_sum_type,Fintype.prod_unique (fun _ : Unit => _)]
  apply congrArg (· * i.M z.2 x.2)
  apply Finset.prod_congr rfl
  intro r _
  rw [edge]
  rfl

omit [IsGalois ℚ E] in
theorem predict1557 (hm : ∀ a b, q.p.mix a b =
      ∏ k, grid1498Wide d t k (q.word a k) (q.word b k))
    (σ : E →+* ℂ) :
    ∃ (c : Fin q.p.A × Fin (Count d) → ℂ) (v : Fin q.p.A × Alphabet d → ℂ),
      (∀ y, c y ≠ 0 → rank1543 d p₀ t q y < rank1543 d p₀ t q z) ∧
      (∀ x, σ (coefficient1551 d p₀ t q i z x : E) =
        (∑ y, c y * σ (coefficient1551 d p₀ t q i y x : E)) + v x) ∧
      (∑ x, ‖v x‖^2 * scale1557 d p₀ t q F x ^ 2) ≤
        Real.exp (depth1557 d p₀ t q i z F σ)^2 := by
  obtain ⟨c,v,supp,eq,le⟩ := product1557 (matrix1557 d t i) (massTable1557 d p₀ t)
    (row1557 d p₀ t q) (col1557 d p₀ t q) z F
    (coefficient1551 d p₀ t q i)
    (fun y => factorEntry1557 d p₀ t q i y hm) σ
  exact ⟨c,v,fun y h => rankOrder1557 d p₀ t q z y (supp y h),eq,le⟩

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.factorEntry1557
#print axioms Erdos366.Skeleton.Neutral.predict1557
