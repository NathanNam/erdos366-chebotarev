import SK397Unit
import SK394End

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
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
set_option maxHeartbeats 6200000

variable {A : Type} [CommRing A] (φ : A →+* K)
  {N : ℕ} (n : ℕ) (D : A) (c C H B : Fin N → A)
  (a b e f : Fin (N+1) → A) (r s : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)
include hv

theorem chain397
    (ha : ∀ i, v (φ (a i)) ≤ 1) (hb : ∀ i, v (φ (b i)) ≤ 1)
    (hsig : ∀ i, v (φ (c i)) ≤ 1 ∧ v (φ (C i)) ≤ 1 ∧
      v (φ (H i)) ≤ 1 ∧ v (φ (B i)) ≤ 1)
    (hr : ∀ i, v (φ (r i)) = 1) (hs : ∀ i, v (φ (s i)) = 1)
    (ht : ∀ i, v (φ (t i)) = 1)
    (hg : ∀ i, guard393 v (φ D) (φ (e i)) (φ (f i))) :
    let z := final381 n D c C H B a b e f r s t
    (∀ i, v (φ (line382 z i)) ≤ 1) ∧
    ∀ i j, v (φ (((1-D) • matrix382 z.x) i j)) ≤ 1 := by
  have h₁ : v (φ ((1:Aˣ):A)) = 1 := by simp
  apply whole394 v hv φ n D c C H B a b e f r s t
  · rw [unit397 v φ (hr _) h₁]
    exact ha _
  · rw [unit397 v φ (hs _) h₁]
    exact hb _
  · intro i
    obtain ⟨hc,hC,hH,hB⟩ := hsig i
    refine ⟨shift397 v (hg i.succ) ?_ ?_,hc,hC,(ht i).le,?_,hH,?_,hB⟩
    · rw [unit397 v φ (hr _) (ht _),front397 v φ (hr _)]
    · rw [unit397 v φ (hs _) (ht _),front397 v φ (hs _)]
    · rw [unit397 v φ (hr _) (ht _)]
      exact ha _
    · rw [unit397 v φ (hs _) (ht _)]
      exact hb _
  · exact shift397 v (hg 0) (front397 v φ (hr _) _) (front397 v φ (hs _) _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chain397
