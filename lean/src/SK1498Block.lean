import SK1497End
import SK1498Literal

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

variable {I B D : Type} [Fintype I] [Fintype B] [DecidableEq I]
    (r : Readings E I G) (M : Matrix D I (𝓞 E)) (o : I ≃ D)
    (e : Fin r.A × I ≃ I × B) (L₀ : B → B → 𝓞 E)

def reads1498 : Prop :=
  ∀ i : I × B, ∀ b : Fin (batch G), ∀ z : r.Ω,
    (literal r (e.symm i).1 b (M (o (e.symm i).2))).x z =
      ∑ y, L₀ i.2 y * r.value (e.symm (i.1,y)).1 b (e.symm (i.1,y)).2 z

omit [IsGalois ℚ E] in
theorem block1498
    (h : ∀ i j : Fin r.A × I, r.mix i.1 j.1 * M (o i.2) j.2 =
      if (e i).1 = (e j).1 then L₀ (e i).2 (e j).2 else 0) :
    reads1498 r M o e L₀ := by
  intro i b z
  have H := literalReindex1498 r M ((e.symm i).1,o (e.symm i).2) b z e.symm
  refine H.trans ?_
  dsimp only
  have h' (j : I × B) :
      r.mix (e.symm i).1 (e.symm j).1 * M (o (e.symm i).2) (e.symm j).2 =
        if i.1 = j.1 then L₀ i.2 j.2 else 0 := by
    simpa only [Equiv.apply_symm_apply] using h (e.symm i) (e.symm j)
  simp only [h',Fintype.sum_prod_type_right,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reads1498
#print axioms Erdos366.Skeleton.Neutral.block1498
