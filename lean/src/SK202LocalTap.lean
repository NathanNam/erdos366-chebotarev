import SK184Cold
import SK157End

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


open Erdos366.Skeleton.ShortRows
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  (p : Nat.Primes) (v : PPlace E p.val)

/-- The flag row after priming, in exactly one of the selected blocks.
The symmetric block keeps every coordinate and a scalar block keeps one. -/
theorem signalLocal202 (α : Fin a.A) (r : Fin (batch G)) (h : Option S)
    (i : Idx n h) (ω : (first d a).Ω) :
    signal (first d a) α r
      (localBasis d b p v (b.readAt.symm (.inr (column n h i)))) ω =
      ∑ c : Idx n h, flag d b p v (column n h i) (column n h c) *
        signalY184 d a (α,r,column n h c) ω := by
  rw [signal_primed d (localBasis d b p v) r _ (first d a) α ω, Fintype.sum_sum_type]
  cases h with
  | none =>
    simp [localBasis,flag,column,Fintype.sum_sum_type,primedValue,signalY184]
    rfl
  | some s =>
    let : Unique (Idx n (some s)) := inferInstanceAs (Unique (Fin 1))
    conv_rhs => rw [Fintype.sum_unique]
    simp [localBasis,flag,column,Fintype.sum_sum_type,primedValue,signalY184]
    rfl

/-- Read the outer observations and the exact weighted tap on each
changed block from the same assignment. No vanishing weight is required. -/
theorem localTap202 (Z : ScaledModel v.val a.κ₀) {W : World Z.series}
    {u : W.Val (fun _ => (first d a).Ω)}
    (hu : W.Sees ((changed d b t U a l p v).read Z) u) :
    W.Sees ((plain184 d b U a l).read Z) u ∧
    ∀ (α : Fin a.A) (r : Fin (batch G)) (h : Option S) (i : Idx n h),
      W.HasTapMod (.full a.out) (a.floor α + (t h + ShortRows.weight b.family n h p v i)) 0
        (fun j ω => ∑ c : Idx n h, flag d b p v (column n h i) (column n h c) *
          signalY184 d a (α,r,column n h c) (u j ω)) := by
  rw [changed,WindowPrice.Test.read_add,World.sees_sup,seesExtension] at hu
  constructor
  · rw [plain184,WindowPrice.Test.read_add,World.sees_sup,outer184,seesGrid]
    refine ⟨hu.1,hu.2.1,fun α r i => (seesCell Z _ _).mpr ⟨hu.2.1,?_⟩⟩
    have ht := hu.2.2 α r (b.readAt.symm (.inl i))
    have hb : localBasis d b p v (b.readAt.symm (.inl i)) = pureBasis d b.rows (.inl i) := by
      funext c
      simp [localBasis]
    rw [hb, localDepth, Equiv.apply_symm_apply, Sum.elim_inl] at ht
    exact ht
  · intro α r h i
    have ht := hu.2.2 α r (b.readAt.symm (.inr (column n h i)))
    have he : localDepth d b t U p v (b.readAt.symm (.inr (column n h i))) =
        t h + ShortRows.weight b.family n h p v i := by
      cases h <;> simp [localDepth,column,block,w,ShortRows.weight]
      rfl
    rw [he] at ht
    exact ht.congr (.of_forall fun j => funext fun ω =>
      signalLocal202 d b a p v α r h i (u j ω))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signalLocal202
#print axioms Erdos366.Skeleton.Neutral.localTap202
