import SK1688End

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


open Finset Erdos366.Columns OAI.NumberTheory.Beal.Profile
open scoped BigOperators NumberField
set_option maxHeartbeats 1000000
set_option maxRecDepth 12500
omit [IsGalois ℚ E]
variable {A C : Type} [Fintype C] (F : Gal(E/ℚ) → Finset A) (D : A → Band)
    (o : Gal(E/ℚ) → A → ℕ) (W : C → Band) (m : ℕ)
    (h : Gal(E/ℚ) → C → Fin m → ℝ) (a β : ℝ)

def slots1695 {C : Type} [Fintype C] (m : ℕ) (g : Gal(E/ℚ)) := (F g).disjSum (univ : Finset (C × Fin m))

def band1695 (m : ℕ) : A ⊕ (C × Fin m) → Band :=
  Sum.elim D (fun x => W x.1)

def orders1695 {C : Type} (m : ℕ) (g : Gal(E/ℚ)) : A ⊕ (C × Fin m) → ℕ :=
  Sum.elim (o g) (fun x => x.2.val+1)

def heights1695 {A : Type} (g : Gal(E/ℚ)) : A ⊕ (C × Fin m) → ℝ :=
  Sum.elim (fun _ => a+β) (fun x => a+h g x.1 x.2)

theorem price1695 (hβ : 0 ≤ β) (hh : ∀ g c i, 0 ≤ h g c i)
    (ho : ∀ g, ∀ i ∈ F g, o g i ≤ m)
    (sep : ∀ i j, i ≠ j → Disjoint ((Sum.elim D W i : Band) : Set ℝ) ((Sum.elim D W j : Band) : Set ℝ)) :
    β * (∑ g, ∑ b ∈ F g, (o g b:ℝ)*(D b).len) +
      (∑ g, ∑ c, ∑ i : Fin m, (W c).len * h g c i) ≤
    ∑ g, area1668 (slots1695 (C:=C) F m g) (band1695 D W m) (orders1695 (C:=C) o m g)
      (fun i => heights1695 (A:=A) m h a β g i - a) m := by
  rw [mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  have hs := difference1688 (a:=a) (F g) (univ : Finset C) (o g) D W β m (h g) hβ
    (fun c _ => hh g c) (ho g) (fun i _ j _ => sep i j)
  rw [mul_comm,univ_product_univ] at hs
  exact hs

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slots1695
#print axioms Erdos366.Skeleton.Neutral.band1695
#print axioms Erdos366.Skeleton.Neutral.orders1695
#print axioms Erdos366.Skeleton.Neutral.heights1695
#print axioms Erdos366.Skeleton.Neutral.price1695
