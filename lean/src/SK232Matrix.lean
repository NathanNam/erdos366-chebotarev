import SK228End
import Mathlib.Data.Matrix.Block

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


variable {C D Y I : Type} (e : C ⊕ D ≃ Y) (M : Matrix I C (𝓞 E))
omit [IsGalois ℚ E] [NumberField E]

/-- Keep M on the selected coordinates and retain all the other coordinates
unchanged. The equivalence only relabels columns. -/
def pad232 : Matrix (I ⊕ D) Y (𝓞 E) :=
  (Matrix.fromBlocks M 0 0 (1 : Matrix D D (𝓞 E))).submatrix id e.symm

theorem padLeft232 (i : I) (z : C ⊕ D) :
    pad232 e M (.inl i) (e z) = Sum.elim (M i) (fun _ => 0) z := by
  cases z <;> simp [pad232]

theorem padRight232 (b : D) (z : C ⊕ D) :
    pad232 e M (.inr b) (e z) =
      Sum.elim (fun _ => 0) ((1 : Matrix D D (𝓞 E)) b) z := by
  cases z <;> simp [pad232]

variable [Fintype C] [Fintype D] [Fintype Y]

theorem padAct232 (u : Y → 𝓞 E) :
    (pad232 e M).mulVec u =
      Sum.elim (M.mulVec (fun c => u (e (.inl c)))) (fun b => u (e (.inr b))) := by
  have he : (pad232 e M).mulVec u =
      (Matrix.fromBlocks M 0 0 (1 : Matrix D D (𝓞 E))).mulVec (u ∘ e) := by
    funext i
    unfold Matrix.mulVec dotProduct
    rw [← e.sum_comp (fun y => pad232 e M i y * u y)]
    simp [pad232]
  simp only [he, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
    add_zero, zero_add, Function.comp_def]

theorem padBijective232 (h : Function.Bijective M.mulVec) :
    Function.Bijective (pad232 e M).mulVec := by
  constructor
  · intro u v huv
    rw [padAct232, padAct232] at huv
    have hc : (fun c => u (e (.inl c))) = (fun c => v (e (.inl c))) :=
      h.1 (funext fun i => congrFun huv (.inl i))
    funext y
    obtain ⟨c | b, rfl⟩ := e.surjective y
    · exact congrFun hc c
    · exact congrFun huv (.inr b)
  · intro w
    obtain ⟨u,hu⟩ := h.2 (fun i => w (.inl i))
    refine ⟨Sum.elim u (fun b => w (.inr b)) ∘ e.symm, ?_⟩
    rw [padAct232]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, hu]
    funext j
    cases j <;> rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pad232
#print axioms Erdos366.Skeleton.Neutral.padLeft232
#print axioms Erdos366.Skeleton.Neutral.padRight232
#print axioms Erdos366.Skeleton.Neutral.padAct232
#print axioms Erdos366.Skeleton.Neutral.padBijective232
