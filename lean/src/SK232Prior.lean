import SK232Take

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



open WindowPrice
open scoped BigOperators
variable (p : Plan d G) {C D Y I : Type} [Fintype C] [Fintype D] [Fintype Y] [Fintype I]
  (j : Y → Alphabet d) (e : C ⊕ D ≃ Y)

omit [IsGalois ℚ E] in
theorem priorPull232 (f : C → Y) (pr : Finset Nat.Primes) (l : ℕ) :
    (prior228 (restrictTo d p (j ∘ f)) pr l).pull (local232 d p j f) =
    ∑ a : Fin p.A, ∑ c : C, project d p j a (f c) (piecePrior228 d p pr l a (j (f c))) := by
  rw [← priorAssembly228]
  erw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  erw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact pull_twice (local232 d p j f) (show (context d p (j ∘ f)).Local
    (p.pkt a (j (f c))).env (fun w => w (a,c)) from fun _ _ _ h => h (a,c))
    (piecePrior228 d p pr l a (j (f c)))

omit [IsGalois ℚ E] in
theorem priorSplit232 (pr : Finset Nat.Primes) (l : ℕ) :
    let f : C → Y := fun c => e (.inl c)
    let g : D → Y := fun b => e (.inr b)
    prior228 (restrictTo d p j) pr l =
      (prior228 (restrictTo d p (j ∘ f)) pr l).pull (local232 d p j f) +
        (prior228 (restrictTo d p (j ∘ g)) pr l).pull (local232 d p j g) := by
  intro f g
  rw [priorPull232,priorPull232,← priorAssembly228]
  erw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  erw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priorPull232
#print axioms Erdos366.Skeleton.Neutral.priorSplit232
