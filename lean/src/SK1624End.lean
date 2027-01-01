import SK1500Normal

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
open Global366.GainLink.Packet WindowPrice
set_option maxRecDepth 20000

variable (p : Plan d G) (e : Fin p.A × Alphabet d ≃ Alphabet d × Fin 1)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ) (b : ℝ) (i : Alphabet d)

omit [IsGalois ℚ E] in
theorem rows1624 :
    localRows1499 d p e (fun _ _ => 1) (fun _ => b) i =
      ∑ j, atomPull1499 d p e i j
        (pieceTap228 d p 0 b (e.symm (i,j)).1 (e.symm (i,j)).2) := by
  rw [localRows1499]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pieceTap228,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  erw [atomPull1499,Test.tap,Test.tap,Test.pull_run]
  apply congrArg (fun t => Test.run (.tap t) b)
  apply Tap.ext
  · rfl
  · funext z
    change (∑ y, (1 : 𝓞 E) * (atom1499 d p e i y).value k (z y)) =
      (atom1499 d p e i j).value k (z j)
    rw [Fintype.sum_unique,one_mul,Subsingleton.elim j default]
  · rfl

omit [IsGalois ℚ E] in
theorem bill1624 :
    sys.C.cost (low1499 d p e pr l i + localRows1499 d p e (fun _ _ => 1) (fun _ => b) i) =
      sys.C.cost (piece228 d p pr l b (e.symm (i,0)).1 (e.symm (i,0)).2) := by
  let T := fun j => piece228 d p pr l b (e.symm (i,j)).1 (e.symm (i,j)).2
  have h : low1499 d p e pr l i + localRows1499 d p e (fun _ _ => 1) (fun _ => b) i =
      ∑ j, atomPull1499 d p e i j (T j) := by
    simp only [low1499,rows1624,T,piece228,map_add,Finset.sum_add_distrib]
  rw [h]
  exact (sys.C_transfer.cost_pi T).trans (Fintype.sum_unique _)

omit [IsGalois ℚ E] in
theorem rawSingleton1624 (hp : p.A = 1) :
    raw1500 d p e (fun _ _ => 1) sys pr l (fun _ => b) i =
      pieceNet228 d p sys pr l b (e.symm (i,0)).1 (e.symm (i,0)).2 + prefix1500 E pr l G := by
  have hn : normalizer (XZ d p) = (batch G:ℝ) * p.out.mass := by
    change (p.A:ℝ) * batch G * p.out.mass = _
    rw [hp,Nat.cast_one,one_mul]
  apply (sub_eq_iff_eq_add).mp
  rw [← fee1500,cost1499,bill1624,groupDebt1499,Fintype.sum_unique,hn,
    pieceNet228,bill228,sub_add_eq_sub_sub]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rows1624
#print axioms Erdos366.Skeleton.Neutral.bill1624
#print axioms Erdos366.Skeleton.Neutral.rawSingleton1624
