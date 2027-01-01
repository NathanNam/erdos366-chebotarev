import SK182Stage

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.ManyBlocks Erdos366.BlockFlag Erdos366.HeadBlock
open Erdos366.Leading Erdos366.SourceLists Erdos366.Fibres Erdos366.Cells
open OAI.NumberTheory.Beal.Jets MeasureTheory
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)
  (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
  (R : Bases (𝓞 E) B)
local notation "e₀" => Erdos366.SplitDigits.incl v.val
local notation "Y₀" => listData182 d b v.val e₀

def dim198 (n : ℕ) (h : Option S) : ℕ := h.elim (n+1) (fun _ => 1)
def col198 (n : ℕ) : (h : Option S) → Fin (dim198 n h) → Coord n S
  | none => Sum.inl
  | some k => fun _ => Sum.inr k

omit [Fintype S] in
theorem colBlock198 (h : Option S) (i : Fin (dim198 n h)) :
    SlotEnergy.block (col198 n h i) = h := by cases h <;> rfl

omit [Fintype S] in
theorem colInj198 (n : ℕ) (h : Option S) : Function.Injective (col198 n h) := by
  cases h with
  | none => exact Sum.inl_injective
  | some k => exact fun x y _ => Subsingleton.elim (α := Fin 1) x y

omit [Fintype S] in
theorem colOnto198 (i : Coord n S) (h : Option S) (hi : SlotEnergy.block i = h) :
    ∃ a, col198 n h a = i := by
  subst h
  cases i with
  | inl j => exact ⟨j,rfl⟩
  | inr k => exact ⟨(0 : Fin 1),rfl⟩

def columns198 (ho : owner B = blockOrder182 d b) (h : Option S) :
    Fin (dim198 n h) ≃ {i // owner B i = (rank182 d h).val} :=
  Equiv.ofBijective (fun j => ⟨b.yOrd (col198 n h j), by
    rw [ho,blockOrder182,Equiv.symm_apply_apply,colBlock198]⟩) (by
    constructor
    · exact fun _ _ he => colInj198 n h (b.yOrd.injective (congrArg Subtype.val he))
    · rintro ⟨j,hj⟩
      rw [ho,blockOrder182] at hj
      obtain ⟨i,hi⟩ := colOnto198 _ h ((rank182 d).injective (Fin.ext hj))
      exact ⟨i, Subtype.ext (by dsimp only; rw [hi,Equiv.apply_symm_apply])⟩)

theorem column198 (ho : owner B = blockOrder182 d b) (h : Option S) (j : Fin (dim198 n h)) :
    (columns198 d b B ho h j).val = b.yOrd (col198 n h j) := rfl

theorem shifted198 (ho : owner B = blockOrder182 d b)
    (hs : ∀ (t : Option S → ℝ) j, shifted B (offset182 d t) j =
      t (SlotEnergy.block (b.yOrd.symm j)) + w d b p v (b.yOrd.symm j))
    (h : Option S) (j : Fin (dim198 n h)) :
    shifted B 0 (columns198 d b B ho h j).val = w d b p v (col198 n h j) := by
  have e : offset182 d 0 = 0 := by funext i; simp [offset182]
  rw [← e,hs,column198,Equiv.symm_apply_apply,Pi.zero_apply,zero_add]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.dim198
#print axioms Erdos366.Skeleton.Neutral.col198
#print axioms Erdos366.Skeleton.Neutral.colBlock198
#print axioms Erdos366.Skeleton.Neutral.colInj198
#print axioms Erdos366.Skeleton.Neutral.colOnto198
#print axioms Erdos366.Skeleton.Neutral.columns198
#print axioms Erdos366.Skeleton.Neutral.column198
#print axioms Erdos366.Skeleton.Neutral.shifted198
