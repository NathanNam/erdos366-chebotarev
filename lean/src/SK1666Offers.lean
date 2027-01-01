import SK1666Tri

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


open Erdos366.Skeleton.BasisUse
open Finset
omit [IsGalois ℚ E]
set_option maxHeartbeats 800000
variable {N : ℕ} {A : Type} [Fintype A]

def secure1666 (p : ℕ) (r : Matrix (Fin N) A E) (gain : Fin N → ℝ)
    (ord : A ≃ Fin (Fintype.card A)) (f : A → ℝ) : Prop :=
  let J := {i // 0 < gain i}
  ∃ (last : J → A) (c : J → Fin N → E),
    supply1663 r gain ord last c ∧
    (∀ i j, safe p (c i j)) ∧
    (∀ i a, safe p (∑ j, c i j * r j a)) ∧
    f = credit1663 gain last ∧ (∀ i, f (last i) = gain i.val) ∧
    ∀ a, 0 < f a → ∃ i, last i = a

theorem offers1666 {p : ℕ} {r : Matrix (Fin N) A E} {gain : Fin N → ℝ}
    {H : ℝ} (hH : 0 ≤ H) (hg : ∀ i, 0 ≤ gain i ∧ gain i ≤ H/2)
    (ord : A ≃ Fin (Fintype.card A)) (hs : sweepUse p r gain ord) :
    ∃ f : A → ℝ, secure1666 p r gain ord f ∧
      (∀ G : ℕ, ∀ a, 0 ≤ f a / (G:ℝ)^2 ∧ f a / (G:ℝ)^2 ≤ H / (2 * (G:ℝ)^2)) ∧
      (∑ a, f a) = ∑ i, gain i := by
  obtain ⟨last,c,hi,hc⟩ := hs
  have supply : supply1663 r gain ord last c := by
    refine ⟨hi,fun i => ?_⟩
    have h₁ := fun j => (hc i).1 j |>.2
    have h₂ := (hc i).2.1
    have h₃ := fun a => (hc i).2.2 a |>.2
    refine ⟨h₁,h₂,h₃,?_⟩
    exact recover1663 r ord (last i) _ (c i)
      (fun j hj => h₁ j (lt_of_not_ge fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)))
      h₂ h₃
  refine ⟨credit1663 gain last,⟨last,c,supply,fun i j => ((hc i).1 j).1,
    fun i a => ((hc i).2.2 a).1,rfl,pivotCredit1663 gain last hi,?_⟩,?_,?_⟩
  · intro a ha
    by_contra hn
    have h0 : credit1663 gain last a = 0 :=
      sum_eq_zero fun i _ => ite_eq_right fun he => hn ⟨i,he⟩
    exact ha.ne' h0
  · exact fun g a => rangeCredit1663 gain last hi hH (fun i => (hg i).2) a g
  · rw [totalCredit1663]
    refine sum_subset (filter_subset _ _) ?_
    intro i hi hn
    exact le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩)) (hg i).1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.secure1666
#print axioms Erdos366.Skeleton.Neutral.offers1666
