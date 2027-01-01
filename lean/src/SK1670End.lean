import SK1670Tile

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


open Erdos366.Product Finset
open scoped BigOperators
set_option maxHeartbeats 750000
set_option maxRecDepth 12500
omit [IsGalois ℚ E]
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
    {J K : Type} [Fintype J] [Fintype K]
    (Y : J ⊕ K → Type) [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

theorem hybrid1670 (P : J → ℝ → Read Z.series (fun _ => Env.atom I (∀ i : J ⊕ K, Y i)))
    (s : J → ℝ) (t : K → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ j, Original Z I (∀ i : J ⊕ K, Y i) (Y (.inl j)) (fun y => y (.inl j)) (P j) (s j))
    (ht : ∀ k, 0 ≤ t k) :
    let A : Read Z.series (fun _ => Env.atom I (∀ i : J ⊕ K, Y i)) := Read.tap (up a) (fun _ => id)
    let B := univ.sup (fun j => P j a)
    let C : Read Z.series (fun _ => Env.atom I (∀ i : J ⊕ K, Y i)) :=
      univ.sup (fun k => Read.tap (up (t k + a)) (fun _ y => y (.inr k)))
    (A ⊔ (B ⊔ C)).cost - A.cost =
      Asymptotic.const Z.U (I.mass * ((∑ j, s j) + ∑ k, t k * Real.log (Nat.card (Y (.inr k))))) := by
  intro A B C
  let Q : J ⊕ K → ℝ → Read Z.series (fun _ => Env.atom I (∀ i : J ⊕ K, Y i)) :=
    Sum.elim P (fun k b => Read.tap (up (t k + b)) (fun _ y => y (.inr k)))
  let w := Sum.elim s (fun k => t k * Real.log (Nat.card (Y (.inr k))))
  have good (i : J ⊕ K) : Original Z I (∀ i : J ⊕ K, Y i) (Y i) (fun y => y i) (Q i) (w i) := by
    cases i with
    | inl j => exact h j
    | inr k => exact Original.tap (Z:=Z) (I:=I) (fun y : (∀ i, Y i) => y (.inr k)) (ht k)
  have he := independent_tiles (a:=a) (c:=0) (P:=Q) (s:=w) (Y:=Y) ha good
  have split : (univ.sup fun i => Q i a) = B ⊔ C := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      cases i with
      | inl j => exact (Finset.le_sup (f:=fun k => P k a) (mem_univ j)).trans le_sup_left
      | inr k => exact (le_sup (f:=fun k => Q (.inr k) a) (mem_univ k)).trans le_sup_right
    · apply sup_le_iff.mpr
      exact ⟨Finset.sup_le fun j _ => le_sup (f:=fun i => Q i a) (mem_univ (Sum.inl j : J ⊕ K)),
        Finset.sup_le fun k _ => le_sup (f:=fun i => Q i a) (mem_univ (Sum.inr k : J ⊕ K))⟩
  rw [sub_zero,split,Fintype.sum_sum_type] at he
  exact he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.hybrid1670
