import SK1499Group
import SK228End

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

variable (p : Plan d G) {J : Type} [Fintype J]
    (e : Fin p.A × Alphabet d ≃ Alphabet d × J)

def groupDebt1499 (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
    (i : Alphabet d) : ℝ :=
  ∑ j, (sys.C.cost (tapped d p (e.symm (i,j)).1 (e.symm (i,j)).2) +
    localCap228 d p pr l (e.symm (i,j)).1 (e.symm (i,j)).2 * batch G)

omit [IsGalois ℚ E] in
theorem groupNet1499 (sys : WindowPrice.System E) (pr : Finset Nat.Primes)
    (l : ℕ) (T : Alphabet d → ℝ) :
    (∑ i, T i) / normalizer (XZ d p) - debit228 d p id sys pr l =
      ∑ i, (T i - groupDebt1499 d p e sys pr l i) / normalizer (XZ d p) := by
  let f := fun z : Fin p.A × Alphabet d =>
    sys.C.cost (tapped d p z.1 z.2) + localCap228 d p pr l z.1 z.2 * batch G
  have he : (∑ i, groupDebt1499 d p e sys pr l i) = ∑ a, ∑ c, f (a,c) := by
    have h := e.symm.sum_comp f
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    exact h
  rw [← Finset.sum_div,Finset.sum_sub_distrib,he,sub_div,debit228,background228]
  simp only [f,Finset.sum_add_distrib,← Finset.sum_mul,add_div,id_eq]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.groupDebt1499
#print axioms Erdos366.Skeleton.Neutral.groupNet1499
