import SK1463End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (s : Spacing.Data k)

theorem add1464 {J : Type} [LinearOrder J] (A : J → Finset (Fin k))
    (h : ∀ i j, i < j → ∀ a ∈ A i, ∀ b ∈ A j, a < b) (U : Finset J) :
    ∑ i ∈ U, potential1463 s (A i) ≤ potential1463 s (U.biUnion A) := by
  induction U using Finset.induction_on_min with
  | empty => simp [potential1463,total1463]
  | insert i U hi ih =>
    have hn : i ∉ U := fun h => (hi i h).false
    rw [sum_insert hn,biUnion_insert]
    refine (add_le_add le_rfl ih).trans (super1463 s _ _ ?_)
    intro a ha b hb
    obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hb
    exact h i j (hi j hj) a ha b hb

def embed1464 (j : Fin (min M k)) : Fin (size1456 k M j) ↪ Fin k where
  toFun i := flat1457 hk hM ⟨j,i⟩
  inj' := by
    intro i i' he
    exact eq_of_heq (Sigma.mk.inj ((blocks1457 hk hM).injective
      (show (blocks1457 hk hM) ⟨j,i⟩ = (blocks1457 hk hM) ⟨j,i'⟩ from he))).2

def part1464 (j : Fin (min M k)) := univ.map (embed1464 hk hM j)

theorem cover1464 : univ.biUnion (part1464 hk hM) = univ := by
  apply eq_univ_of_forall
  intro i
  obtain ⟨⟨j,x⟩,rfl⟩ := (blocks1457 hk hM).surjective i
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_map.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem value1464 (j : Fin (min M k)) :
    let t := slice1457 hk hM s j
    potential1463 s (part1464 hk hM j) = interaction802 t + t.r*log t.r/2 := by
  intro t
  have h (a b) : embed1464 hk hM j a = embed1464 hk hM j b ↔ a = b :=
    (embed1464 hk hM j).injective.eq_iff
  simp only [potential1463,total1463,part1464,sum_map,kernel1463,h]
  rfl

theorem loss1464 :
    let t := slice1457 hk hM s
    (∑ j, interaction802 (t j)) ≤ interaction802 s +
      (s.r * log s.r - ∑ j, (t j).r * log (t j).r)/2 := by
  intro t
  have h : ∀ i j, i < j → ∀ a ∈ part1464 hk hM i, ∀ b ∈ part1464 hk hM j, a < b := by
    intro i j hij a ha b hb
    obtain ⟨x,_,rfl⟩ := mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := mem_map.mp hb
    exact before1457 hk hM (x:=⟨i,x⟩) (y:=⟨j,y⟩) hij
  have he := add1464 s _ h univ
  rw [cover1464] at he
  have ht : potential1463 s univ = interaction802 s + s.r * log s.r / 2 := rfl
  simp only [value1464,sum_add_distrib,← Finset.sum_div,ht] at he
  unfold t
  linarith only [he]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.add1464
#print axioms Erdos366.Skeleton.Neutral.embed1464
#print axioms Erdos366.Skeleton.Neutral.part1464
#print axioms Erdos366.Skeleton.Neutral.cover1464
#print axioms Erdos366.Skeleton.Neutral.value1464
#print axioms Erdos366.Skeleton.Neutral.loss1464
