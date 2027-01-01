import SK1502Width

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


open Erdos366.BillIdentity Erdos366.RegisterGate Erdos366.ShadowGate
open Erdos366.UniformStep WindowPrice
open scoped BigOperators NumberField
set_option maxHeartbeats 4400000
set_option maxRecDepth 19000

variable (p : Plan d G) {J : Type} [Fintype J]
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (i : Alphabet d) (j : J)

omit [IsGalois ℚ E] in
theorem slotWidth1502 (r : Entry L E) (G : ℕ) :
    share d r.leaf * r.lo * Real.exp (-pad G) <
    share d r.leaf * r.hi * Real.exp (pad G) := by
  have hs := posShare1502 d r.leaf
  have hp := pad_pos G
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (mul_le_mul_of_nonneg_left r.order hs.le)
    (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_pos _).le
    (mul_pos hs (r.pos.trans_le r.order))

def paid1502 (r : Entry L E) (b : Fin (batch G)) : Test E (small1499 d p e i) :=
  let t := atom1499 d p e i j
  let f := RingOfIntegers.mapRingHom r.aut.toRingHom
  Test.win (Win.marker (p.tag r.leaf) (fun w => f (t.leaf r.leaf b (w j)))
    (fun _ _ he => congrArg f (t.ht _ _ (he j))))
    ⟨_,_,mul_pos (mul_pos (posShare1502 d r.leaf) r.pos) (Real.exp_pos _),slotWidth1502 d r G⟩ r.height

omit [IsGalois ℚ E] in
theorem splitWindow1502 (s : ℝ) (hs : 0 < s) (U : Labels E L) :
    ((list1502 G s hs U).map fun r => ∑ b, paid1502 d p e i j r b).sum =
      atomPull1499 d p e i j (windows d p (e.symm (i,j)).1 (e.symm (i,j)).2
        ((G:ℝ)^300) s hs U) := by
  unfold list1502 windows
  rw [List.map_map,Finset.sum_map_toList,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Function.comp_apply,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  unfold paid1502
  dsimp only [entry1502]
  erw [atomPull1499, Test.win, Test.win, Test.pull_run, Cmd.pull]
  apply congrArg (fun B => Test.win (Win.marker (p.tag r.1)
    (fun w : points1499 d p e i => RingOfIntegers.mapRingHom r.2.1.toRingHom
      ((atom1499 d p e i j).leaf r.1 b (w j)))
    (fun _ _ he => congrArg _ ((atom1499 d p e i j).ht _ _ (he j))))
    B ((G:ℝ)^300) : Band → Test E (small1499 d p e i))
  exact Band.ext (by exact congrArg (· * Real.exp (-pad G)) (mul_assoc _ _ _).symm)
    (by exact congrArg (· * Real.exp (pad G)) (mul_assoc _ _ _).symm)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slotWidth1502
#print axioms Erdos366.Skeleton.Neutral.paid1502
#print axioms Erdos366.Skeleton.Neutral.splitWindow1502
