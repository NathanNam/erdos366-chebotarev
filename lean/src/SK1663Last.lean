import SK185Last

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


open Finset
variable {K A : Type} [Field K] [Fintype A] {N : ℕ}

def supply1663 (r : Matrix (Fin N) A K) (gain : Fin N → ℝ)
    (ord : A ≃ Fin (Fintype.card A))
    (last : {i // 0 < gain i} → A) (c : {i // 0 < gain i} → Fin N → K) : Prop :=
  Function.Injective last ∧ ∀ i,
    (∀ j, gain j < gain i.val → c i j = 0) ∧
    let t := fun a => ∑ j, c i j * r j a
    t (last i) = 1 ∧ (∀ a, ord (last i) < ord a → t a = 0) ∧
    ∀ x : A → K,
      (∑ j ∈ univ.filter (fun j => gain i.val ≤ gain j), c i j * (∑ a, r j a * x a)) -
      (∑ a ∈ univ.filter (fun a => ord a < ord (last i)), t a * x a) = x (last i)

theorem recover1663 (r : Matrix (Fin N) A K) (ord : A ≃ Fin (Fintype.card A))
    (a : A) (s : Finset (Fin N)) (c : Fin N → K)
    (hc : ∀ j, j ∉ s → c j = 0)
    (hp : (∑ j, c j * r j a) = 1)
    (hz : ∀ z, ord a < ord z → (∑ j, c j * r j z) = 0) (x : A → K) :
    (∑ j ∈ s, c j * (∑ z, r j z * x z)) -
    (∑ z ∈ univ.filter (fun z => ord z < ord a), (∑ j, c j * r j z) * x z) = x a := by
  rw [Finset.sum_subset (subset_univ s)
    (f := fun j => c j * ∑ z, r j z * x z) (by intro j _ hj; rw [hc j hj,zero_mul])]
  simp only [Finset.mul_sum,← mul_assoc]
  rw [sum_comm,sub_eq_iff_eq_add]
  let B := univ.filter fun z => ord z < ord a
  have hne : a ∉ B := by simp [B]
  have he : (∑ z, ∑ j, c j * r j z * x z) =
      ∑ z ∈ insert a B, (∑ j, c j * r j z) * x z := by
    simp only [Finset.sum_mul]
    symm
    refine sum_subset (subset_univ _) ?_
    intro z _ hn
    have hlt : ord a < ord z := by
      refine lt_of_le_of_ne (le_of_not_gt ?_) ?_
      · exact fun h => hn (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
      · exact fun h => hn (mem_insert.mpr (Or.inl (ord.injective h).symm))
    rw [← Finset.sum_mul,hz z hlt,zero_mul]
  rw [he,sum_insert hne,hp,one_mul]

theorem last1663 (r : Matrix (Fin N) A K) (gain : Fin N → ℝ)
    (ord : A ≃ Fin (Fintype.card A)) (hi : LinearIndependent K (fun j a => r j a)) :
    ∃ last c, supply1663 r gain ord last c := by
  let I := {i // 0 < gain i}
  obtain ⟨last,hinj,hl⟩ := last185 r gain ord hi
  have step (i : I) : ∃ c : Fin N → K,
      (∀ j, gain j < gain i.val → c j = 0) ∧
      (∑ j, c j * r j (last i)) = 1 ∧
      ∀ a, ord (last i) < ord a → (∑ j, c j * r j a) = 0 := by
    obtain ⟨u,hu,hn,hz⟩ := hl i
    let t := fun a => ∑ j, u j * r j a
    let c := fun j => u j / t (last i)
    have he (a : A) : (∑ j, c j * r j a) = t a / t (last i) := by
      unfold c
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div]
    refine ⟨c,fun j hj => ?_,?_,fun a ha => ?_⟩
    · simp [c,hu j hj]
    · rw [he,div_self (show t (last i) ≠ 0 from hn)]
    · rw [he,show t a = 0 from hz a ha,zero_div]
  choose c hc using step
  refine ⟨last,c,hinj,fun i => ⟨(hc i).1,(hc i).2.1,(hc i).2.2,?_⟩⟩
  exact recover1663 r ord (last i) _ (c i)
    (fun j hj => (hc i).1 j (lt_of_not_ge fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)))
    (hc i).2.1 (hc i).2.2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supply1663
#print axioms Erdos366.Skeleton.Neutral.recover1663
#print axioms Erdos366.Skeleton.Neutral.last1663
