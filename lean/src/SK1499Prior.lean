import SK1499Group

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

open WindowPrice
variable (p : Plan d G) {I J : Type} [Fintype I] [Fintype J]
    (e : Fin p.A × Alphabet d ≃ I × J)

def low1499 (pr : Finset Nat.Primes) (l : ℕ) (i : I) : Test E (small1499 d p e i) :=
  ∑ j, atomPull1499 d p e i j (piecePrior228 d p pr l (e.symm (i,j)).1 (e.symm (i,j)).2)

omit [IsGalois ℚ E] [Fintype I] in
theorem projectPair1499 (i : I) (j : J) (t : Test E (atom1499 d p e i j).env) :
    project d p id (e.symm (i,j)).1 (e.symm (i,j)).2 t =
      pull1499 d p e i (atomPull1499 d p e i j t) := by
  exact (pull_twice (cutLocal1499 d p e i)
    (g := fun w : points1499 d p e i => w j) (Z := (atom1499 d p e i j).env)
    (fun _ _ _ he => he j) t).symm

omit [IsGalois ℚ E] in
theorem priorGroups1499 (pr : Finset Nat.Primes) (l : ℕ) :
    prior228 (XZ d p) pr l = ∑ i, pull1499 d p e i (low1499 d p e pr l i) := by
  let f := fun z : Fin p.A × Alphabet d => project d p id z.1 z.2 (piecePrior228 d p pr l z.1 z.2)
  have hf : prior228 (XZ d p) pr l = ∑ z, f z := by
    rw [Fintype.sum_prod_type]
    exact (priorAssembly228 d p id pr l).symm
  rw [hf, ← e.symm.sum_comp f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [low1499,map_sum]
  exact Finset.sum_congr rfl fun j _ => projectPair1499 d p e i j _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.low1499
#print axioms Erdos366.Skeleton.Neutral.projectPair1499
#print axioms Erdos366.Skeleton.Neutral.priorGroups1499
