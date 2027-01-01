import SK364Order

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
set_option maxHeartbeats 1200000
variable {I J : Type} [Fintype I]


def first368 (p : I → ℕ) (f : I → J) (i : I) :=
  ((univ.filter (fun a => f a = f i)).image p).min'
    ⟨p i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩

theorem least368 (p : I → ℕ) (f : I → J) (i : I) :
    (∃ a, f a = f i ∧ p a = first368 p f i) ∧
    ∀ b, f b = f i → first368 p f i ≤ p b := by
  let A := univ.filter (fun a => f a = f i)
  have hn : (A.image p).Nonempty :=
    ⟨p i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
  obtain ⟨a,ha,he⟩ := mem_image.mp (min'_mem (A.image p) hn)
  refine ⟨⟨a,(mem_filter.mp ha).2,he⟩,?_⟩
  intro b hb
  exact min'_le _ _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩)

theorem fibres368 (p : I → ℕ) (f : I → J) (hp : Function.Injective p)
    (i j : I) : first368 p f i = first368 p f j ↔ f i = f j := by
  obtain ⟨⟨a,ha,h₁⟩,hl⟩ := least368 p f i
  obtain ⟨⟨b,hb,h₂⟩,hr⟩ := least368 p f j
  constructor
  · intro e
    have h := hp (h₁.trans (e.trans h₂.symm))
    exact ha.symm.trans ((congrArg f h).trans hb)
  · intro e
    exact le_antisymm ((hl b (hb.trans e.symm)).trans_eq h₂)
      ((hr a (ha.trans e)).trans_eq h₁)

theorem between368 (p : I → ℕ) (f : I → J) (hp : Function.Injective p)
    (hc : ∀ a b d, p a < p b → p b < p d → f a = f d → f a = f b)
    (i j : I) (h : first368 p f i < first368 p f j) : p i < p j := by
  obtain ⟨⟨a,ha,he⟩,_⟩ := least368 p f i
  have hj := (least368 p f j).2 j rfl
  have h₁ := he.trans_lt (h.trans_le hj)
  by_contra! h₂
  have hne : f i ≠ f j := mt (fibres368 p f hp i j).mpr h.ne
  rcases h₂.eq_or_lt with eq|lt
  · exact hne (congrArg f (hp eq).symm)
  · exact hne (ha.symm.trans (hc a j i h₁ lt ha))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.first368
#print axioms Erdos366.Skeleton.Neutral.least368
#print axioms Erdos366.Skeleton.Neutral.fibres368
#print axioms Erdos366.Skeleton.Neutral.between368
