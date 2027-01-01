import SK1666End
import SK1664End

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


open Erdos366.Skeleton.BasisUse Finset
open scoped NumberField BigOperators
omit [IsGalois ℚ E]
variable {p : ℕ} (hp : p.Prime) (r : ℕ) {m : ℕ} {A : Type} [Fintype A]
    {M : Matrix (Fin m) A E} {gain : Fin m → ℝ} {ord : A ≃ Fin (Fintype.card A)} {f : A → ℝ}

theorem relation1678 (h : secure1666 p M gain ord f)
    (hm : ∀ i, 0 < gain i → ∀ b, M i b ∈ integral1664 E p)
    (c : A) (hc : 0 < f c) :
    ∃ (w : Fin m → ModO E (p^r)) (z : A → ModO E (p^r)), ∀ X : A → 𝓞 E,
      (∑ i ∈ univ.filter (fun i => f c ≤ gain i), w i *
        (∑ b, red1664 hp r (M i b) * modO (p^r) (X b))) -
      (∑ b ∈ univ.filter (fun b => ord b < ord c), z b * modO (p^r) (X b)) =
        modO (p^r) (X c) := by
  obtain ⟨last,C,sup,hC,ho,_,hg,hl⟩ := h
  obtain ⟨i,rfl⟩ := hl c hc
  let t (b : A) := ∑ j, C i j * M j b
  refine ⟨fun j => red1664 hp r (C i j),fun b => red1664 hp r (t b),?_⟩
  intro X
  rw [hg i,sub_eq_iff_eq_add]
  let S := univ.filter fun j => gain i.val ≤ gain j
  let P₀ := univ.filter fun b => ord b < ord (last i)
  let z (j : Fin m) := ∑ b, M j b * (X b:E)
  have left (j) (hj : j ∈ S) (b) := hm j (i.property.trans_le (mem_filter.mp hj).2) b
  have hx (b) := int1664 p (X b)
  have hz (j) (hj : j ∈ S) : z j ∈ integral1664 E p :=
    (integral1664 E p).sum_mem fun b _ => (integral1664 E p).mul_mem (left j hj b) (hx b)
  have ht (b) : t b ∈ integral1664 E p := safe1664 (ho i b)
  have hs (j) (hj : j ∈ S) := (integral1664 E p).mul_mem (safe1664 (hC i j)) (hz j hj)
  have hy (b) (_ : b ∈ P₀) := (integral1664 E p).mul_mem (ht b) (hx b)
  have h₁ : (∑ j ∈ S, red1664 hp r (C i j) *
        (∑ b, red1664 hp r (M j b) * modO (p^r) (X b))) =
      red1664 hp r (∑ j ∈ S, C i j * z j) := by
    rw [redSum1664 hp r S _ hs]
    refine sum_congr rfl fun j hj => ?_
    rw [redMul1664 hp r (safe1664 (hC i j)) (hz j hj)]
    refine congrArg (red1664 hp r (C i j) * ·) ?_
    unfold z
    rw [redSum1664 hp r univ _ (fun b _ => (integral1664 E p).mul_mem (left j hj b) (hx b))]
    exact sum_congr rfl fun b _ => by
      rw [redMul1664 hp r (left j hj b) (hx b),redInt1664]
  have h₂ : (∑ b ∈ P₀, red1664 hp r (t b) * modO (p^r) (X b)) =
      red1664 hp r (∑ b ∈ P₀, t b * (X b:E)) := by
    rw [redSum1664 hp r P₀ _ hy]
    exact sum_congr rfl fun b _ => by rw [redMul1664 hp r (ht b) (hx b),redInt1664]
  have eq : (∑ j ∈ S, C i j * z j) = (X (last i):E) + ∑ b ∈ P₀, t b * (X b:E) :=
    sub_eq_iff_eq_add.mp ((sup.2 i).2.2.2 fun b => (X b:E))
  rw [h₁,h₂,eq,redAdd1664 hp r (hx (last i)) ((integral1664 E p).sum_mem hy),redInt1664]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.relation1678
