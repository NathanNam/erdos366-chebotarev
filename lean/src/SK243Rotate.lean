import SK240End
import SK224End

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


omit [IsGalois ℚ E] in
/-- An automorphism permutes the places over one rational prime and
preserves their individual local weights. -/
theorem rotate243 (p : Nat.Primes) (r : Gal(E/ℚ)) (f : FinPlace E → ℝ) :
    (∑ v : PPlace E p.val, v.place.weight * f (r • v.val)) =
      ∑ v : PPlace E p.val, v.place.weight * f v.val := by
  let move (g : Gal(E/ℚ)) (v : PPlace E p.val) : PPlace E p.val :=
    ⟨g • v.val, by rw [FinPlace.resPrime_smul]; exact v.property⟩
  let e : PPlace E p.val ≃ PPlace E p.val :=
    { toFun := move r
      invFun := move r⁻¹
      left_inv := fun v => Subtype.ext (inv_smul_smul r v.val)
      right_inv := fun v => Subtype.ext (smul_inv_smul r v.val) }
  refine Fintype.sum_equiv e _ _ fun v => ?_
  exact congrArg (fun a => a * f (r • v.val)) (Place.weight_smul r v.place).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rotate243
