import SK520End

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


open PowerPrice Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {X Y D D' : Type}
set_option maxHeartbeats 1800000

theorem pull564 {L : PriceModel} (p : Y → X)
    {B : Body L X} {f : Fam L.K X} {g : Fam L.K Y}
    (hf : f ∈ B.lower) (hs : (f.comap p).Sim L.int g) :
    g ∈ (B.comap p).lower := by
  have ht := ((B.out_gen.sim hf).comap p).trans hs
  rw [B.out_gen.comap p]
  exact ht

variable [Fintype D] [Fintype D']

theorem power564 [Finite X] [Finite Y] (L : PriceModel) (a : Plane)
    (p : Y → X) (e : D ≃ D') (y : D → X → L.K) (z : D' → Y → L.K)
    (hy : ∀ i x, L.av (y i x) ≤ 1) (hz : ∀ i x, z (e i) x = y i (p x)) :
    (∑ i, (Leg.power L (y i)).atSite a).comap p =
      ∑ i, (Leg.power L (z i)).atSite a := by
  rw [Body.comap_sum]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [Leg.comap_atSite, Leg.comap_power (hy i) p,
      show z (e i) = y i ∘ p from funext (hz i)]

abbrev gear564 {B : Type} (a : Plane)
    (f : X → (D → Fin (Nat.card X)) → B) : Fam B X :=
  ⟨D → Fin (Nat.card X),
   Layout.pi (A := fun _ : D => Fin (Nat.card X))
     (fun _ => Layout.atom a (Fin (Nat.card X))), f⟩

theorem sim564 (L : PriceModel) (a : Plane) (p : Y → X) (e : D ≃ D')
    (h : Nat.card Y = Nat.card X)
    (f : X → (D → Fin (Nat.card X)) → L.K)
    (g : Y → (D' → Fin (Nat.card Y)) → L.K)
    (hc : ∀ x j, g x j = f (p x) (fun i => Fin.cast h (j (e i)))) :
    ((gear564 a f).comap p).Sim L.int (gear564 a g) := by
  refine Fam.sim_pull (fun j i => Fin.cast h (j (e i))) ?_ hc
  intro t j k hj i ht
  exact congrArg (Fin.cast h) (hj (e i) ht)

theorem lower564 [Finite X] [Finite Y] (L : PriceModel) (a : Plane)
    (p : Y ≃ X) (e : D ≃ D') (y : D → X → L.K) (z : D' → Y → L.K)
    (hy : ∀ i x, L.av (y i x) ≤ 1) (hz : ∀ i x, z (e i) x = y i (p x))
    (f : X → (D → Fin (Nat.card X)) → L.K)
    (g : Y → (D' → Fin (Nat.card Y)) → L.K)
    (hc : ∀ x j, g x j = f (p x) (fun i => Fin.cast (Nat.card_congr p) (j (e i))))
    (hf : gear564 a f ∈ (∑ i, (Leg.power L (y i)).atSite a).lower) :
    gear564 a g ∈ (∑ i, (Leg.power L (z i)).atSite a).lower := by
  have h := pull564 p hf (sim564 L a p e _ f g hc)
  rw [power564 L a p e y z hy hz] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pull564
#print axioms Erdos366.Skeleton.Neutral.power564
#print axioms Erdos366.Skeleton.Neutral.gear564
#print axioms Erdos366.Skeleton.Neutral.sim564
#print axioms Erdos366.Skeleton.Neutral.lower564
