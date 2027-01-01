import SK212End
import SK232End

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


open Global366.GainLink.Packet

/-- The actual alphabet has positive layers only on the positive-mass
packets of its first summand. All padded and reserve letters are empty. -/
def marks242 : Alphabet d → Profile (Gal(E/ℚ)) :=
  Sum.elim (Sum.elim (fun i : ↥d.positiveMass => counts d.marked i.val) (fun _ => 0))
    (fun _ => 0)

omit [IsGalois ℚ E] in
theorem marksData242 (c : Alphabet d) :
    d.mesh.Step (marks242 d c) ∧ ∀ g u, marks242 d c g u ≤ Fintype.card L := by
  have h0 : d.mesh.Step (0 : Profile (Gal(E/ℚ))) :=
    ⟨d.mesh.positive, d.mesh.increasing, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  rcases c with (i|a)|b
  · exact ⟨d.step i.val, order212 d i.val⟩
  · exact ⟨h0, fun _ _ => Nat.zero_le _⟩
  · exact ⟨h0, fun _ _ => Nat.zero_le _⟩

omit [IsGalois ℚ E] in
/-- The level is strictly positive, so none of the zero profiles adds
an extra generator. This is equality of the predicates on letters. -/
theorem active242 (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) :
    active185 d g u (a+1) = fun c => a+1 ≤ marks242 d c g u := by
  funext c
  apply propext
  rcases c with (i|j)|k <;> simp [active185, marks242]

omit [IsGalois ℚ E] in
/-- Equality at each row, without inverting the reading matrix. -/
theorem deduction242 (M : Rows d) (i : Fin (Count d)) :
    deduction d M i = discount212 d.mesh (Fintype.card L) (marks242 d) M i := by
  simp only [deduction, discount212, jets185, Matrix.one_mul, active242]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marks242
#print axioms Erdos366.Skeleton.Neutral.marksData242
#print axioms Erdos366.Skeleton.Neutral.active242
#print axioms Erdos366.Skeleton.Neutral.deduction242
