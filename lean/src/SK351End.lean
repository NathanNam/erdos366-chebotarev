import SK351Det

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


open Finset Matrix
variable {I B J D : Type} [Fintype I] [Fintype B] [Fintype J] [Fintype D] [DecidableEq D]
set_option maxHeartbeats 1350000

theorem common351 {U : J → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    (a : ∀ j, U j → Option B)
    (A : ∀ j, Matrix (U j) (U j) ℂ) (V : ∀ j, U j → I → U j → ℂ)
    (ha : ∀ j k l b, a j k = some b → a j l = some b → k = l)
    (r : J → B → I) :
    ∃ w : B → I → Cell350 J, ∀ j,
      ‖(row351 (a j) (A j) (V j) (ref351 (r j))).det‖ ≤
        ‖(row351 (a j) (A j) (V j) (fun b => lift350 ∘ w b)).det‖ := by
  refine columns350 r (fun j w => (row351 (a j) (A j) (V j) w).det)
    (fun j => ref351 (r j)) ?_
  intro j b w hw
  by_cases h : ∃ k, a j k = some b
  · obtain ⟨k,hk⟩ := h
    exact Or.inr (slope351 (a j) (A j) (V j) (ha j) w (r j) hw hk)
  left
  intro x
  have he : row351 (a j) (A j) (V j) (Function.update w b x) = row351 (a j) (A j) (V j) w := by
    ext i k
    unfold row351
    rw [Matrix.of_apply,Matrix.of_apply]
    cases hk : a j k with
    | none => rfl
    | some l =>
      have hn : l ≠ b := fun e => h ⟨k,hk.trans (congrArg some e)⟩
      simp only [Option.elim,Function.update_of_ne hn]
  rw [he]

theorem minors351 {U : J → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    (a : ∀ j, U j → Option B)
    (A : ∀ j, Matrix (U j) (U j) ℂ) (V : ∀ j, U j → I → U j → ℂ)
    (ha : ∀ j k l b, a j k = some b → a j l = some b → k = l)
    (r : J → B → I)
    (hr : ∀ j k b, a j k = some b → ∀ i, V j k (r j b) i = A j i k) :
    ∃ w : B → I → ℕ, (∀ b i, w b i ≤ 2 * Fintype.card J) ∧
      ∀ j, ‖(A j).det‖ ≤
        ‖(row351 (a j) (A j) (V j) (fun b i => (w b i : ℂ))).det‖ := by
  obtain ⟨w,hw⟩ := common351 a A V ha r
  refine ⟨fun b i => 2 * (w b i).val,fun b i => Nat.mul_le_mul_left 2
    (Nat.lt_succ_iff.mp (w b i).isLt),?_⟩
  intro j
  have he : row351 (a j) (A j) (V j) (ref351 (r j)) = A j := by
    ext i k
    cases hk : a j k with
    | none => simp only [row351,Matrix.of_apply,hk,Option.elim]
    | some b => exact (read351 (a j) (A j) (V j) _ (r j) rfl hk i).trans (hr j k b hk i)
  have ht := hw j
  rw [he] at ht
  simpa only [Function.comp_def,lift350,Nat.cast_mul,Nat.cast_ofNat] using ht

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.common351
#print axioms Erdos366.Skeleton.Neutral.minors351
