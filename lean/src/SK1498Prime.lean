import SK1497End
import SK1498Tensor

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493 d G cap))

def reorder1498 (M : Rows d) : Matrix (Alphabet d) (Alphabet d) (𝓞 E) :=
  Matrix.of fun i j => M ((reserveOrder187 d).symm i) j

omit [IsGalois ℚ E] in
theorem orderIdentity1498 : reorder1498 d (reserveRows187 d) = 1 := by
  ext i j
  simp only [reorder1498, Matrix.of_apply, reserveRows187, Equiv.apply_symm_apply,
    Matrix.one_apply]

omit [IsGalois ℚ E] in
theorem reorderBij1498 (M : Rows d) (hM : Function.Bijective M.mulVec) :
    Function.Bijective (reorder1498 d M).mulVec := by
  exact ((Equiv.arrowCongr (reserveOrder187 d) (Equiv.refl (𝓞 E))).bijective).comp hM

def grid1498 (i : Fin (G-1)) : Matrix (Alphabet d) (Alphabet d) (𝓞 E) :=
  past1497 1 (fun m : Move1493 d G cap => reorder1498 d m.M) t i.val

omit [IsGalois ℚ E] in
theorem gridBij1498 (i : Fin (G-1)) : Function.Bijective (grid1498 d t i).mulVec := by
  unfold grid1498
  rcases pastCases1497 (1 : Matrix (Alphabet d) (Alphabet d) (𝓞 E))
    (fun m : Move1493 d G cap => reorder1498 d m.M) t i.val with h|⟨m,h⟩
  · rw [h, ← orderIdentity1498 d]
    exact reorderBij1498 d _ (reserveBij187 d)
  · rw [h]
    exact reorderBij1498 d m.M m.basis

def prime1498 (a : Array1497 d p₀ t W) : Array1497 d p₀ t W where
  p := { a.p with
    mix := Matrix.of (fun i j => ∏ k, grid1498 d t k (a.word i k) (a.word j k))
    unimodular := tensorBij1498 a.word _ (gridBij1498 d t) }
  word := a.word
  width := a.width
  top := a.top

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reorder1498
#print axioms Erdos366.Skeleton.Neutral.orderIdentity1498
#print axioms Erdos366.Skeleton.Neutral.reorderBij1498
#print axioms Erdos366.Skeleton.Neutral.grid1498
#print axioms Erdos366.Skeleton.Neutral.gridBij1498
#print axioms Erdos366.Skeleton.Neutral.prime1498
