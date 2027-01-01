import SK1557End
import SK1656End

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
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
omit [IsGalois ℚ E]

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (F : ℝ)

def pastRows1682 (k : Fin (G-1)) : Rows d :=
  past1497 (reserveRows187 d) Move1493Wide.M t k.val

def pastDepth1682 (α : Fin q.p.A) (σ : E →+* ℂ) :=
  ∑ k, localDepth1557 (pastRows1682 d t k) (massTable1557 d p₀ t (.inl k))
    (key1656 d p₀ t q α k) σ

def pastScale1682 (α : Fin q.p.A) :=
  ∏ k, massTable1557 d p₀ t (.inl k) (q.word α k)

theorem predict1682 (hm : ∀ a b, q.p.mix a b =
      ∏ k, grid1498Wide d t k (q.word a k) (q.word b k))
    (α : Fin q.p.A) (σ : E →+* ℂ) :
    ∃ (c v : Fin q.p.A → ℂ),
      (∀ β, c β ≠ 0 → key1656 d p₀ t q β < key1656 d p₀ t q α) ∧
      (∀ β, σ (q.p.mix α β : E) =
        (∑ γ, c γ * σ (q.p.mix γ β : E)) + v β) ∧
      (∑ β, ‖v β‖^2 * (Real.exp F * pastScale1682 d p₀ t q β)^2) ≤
        Real.exp (F + pastDepth1682 d p₀ t q α σ)^2 := by
  let ρ : Fin q.p.A ≃ (Fin (G-1) → Fin (Count d)) :=
    q.word.trans (Equiv.arrowCongr (Equiv.refl _) (reserveOrder187 d).symm)
  have mat (a b : Fin q.p.A) : q.p.mix a b =
      ∏ k, pastRows1682 d t k (ρ a k) (q.word b k) := by
    rw [hm]
    apply Finset.prod_congr rfl
    intro k _
    have edge : grid1498Wide d t k = reorder1498 d (pastRows1682 d t k) := by
      cases h : t.reverse[k.val]? with
      | none => simp [grid1498Wide,pastRows1682,past1497,h,orderIdentity1498]
      | some m => simp [grid1498Wide,pastRows1682,past1497,h]
    rw [edge]
    rfl
  exact product1557 (pastRows1682 d t) (fun k => massTable1557 d p₀ t (.inl k))
    ρ q.word α F (fun a b => q.p.mix a b) mat σ

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pastRows1682
#print axioms Erdos366.Skeleton.Neutral.pastDepth1682
#print axioms Erdos366.Skeleton.Neutral.pastScale1682
#print axioms Erdos366.Skeleton.Neutral.predict1682
