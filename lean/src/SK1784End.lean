import SK1598End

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
open scoped NumberField
set_option maxHeartbeats 650000
set_option maxRecDepth 11000
omit [IsGalois ℚ E]

structure Appendix1784 (p : Plan d G) where
  extra : ∀ a c, Test E (p.pkt a c).env
  only : ∀ a c, (extra a c).Taps
  reserve : ∀ a c, extra a (Sum.inr (Sum.inr c)) = 0

variable (p : Plan d G) (U : Appendix1784 d p) {C : Type} [Fintype C]
  (j : C → Alphabet d)

def augment1784 : Plan d G :=
  {p with pkt := fun a c => {(p.pkt a c) with
    taps := (p.pkt a c).taps + U.extra a c
    only := (Test.all_add _ _ _).mpr ⟨(p.pkt a c).only,U.only a c⟩}}

theorem tapped1784 (a : Fin p.A) (c : Alphabet d) :
    tapped d (augment1784 d p U) a c = tapped d p a c + U.extra a c := by
  have rearrange (A B C D : Test E (p.pkt a c).env) :
      A + B + C + D = A + C + D + B := by
    rw [add_right_comm A B C, add_right_comm (A+C) B D]
  exact rearrange (p.pkt a c).taps (U.extra a c)
    (∑ b, Test.tap ⟨.full p.out, (p.pkt a c).value b, (p.pkt a c).typed b, 0⟩ 0)
    (∑ l, ∑ b, Test.tap ⟨.full (p.tag l), (p.pkt a c).leaf l b, (p.pkt a c).ht l b, 0⟩ 0)

theorem separates1784 (hs : separates d p) : separates d (augment1784 d p U) := by
  intro a c z w h
  apply hs a c z w
  intro t h₀ ht
  exact h t h₀ (by
    erw [tapped1784 d p U a c]
    exact Multiset.mem_add.mpr (Or.inl ht))

theorem geometry1784 (q : ∀ G, Plan d G) (u : ∀ G, Appendix1784 d (q G))
    (h : geometry d q) : geometry d (fun G => augment1784 d (q G) (u G)) := by
  obtain ⟨⟨a,k,ha,bands⟩,width,mean⟩ := h
  refine ⟨⟨a,k,ha,?_⟩,width,mean⟩
  filter_upwards [bands] with G hG
  exact ⟨hG.1,hG.2.1,separates1784 d (q G) (u G) hG.2.2.1,hG.2.2.2⟩

def extra1784 : Test E (restrictTo d p j).env :=
  ∑ a, ∑ c, project d p j a c (U.extra a (j c))

theorem background1784 :
    (restrictTo d (augment1784 d p U) j).background =
      (restrictTo d p j).background + extra1784 d p U j := by
  change (∑ a, ∑ c, project d p j a c (tapped d (augment1784 d p U) a (j c))) = _
  simp only [tapped1784, map_add, Finset.sum_add_distrib]
  rfl

theorem restricted1784 :
    restrictTo d (augment1784 d p U) j =
      swap1598 (restrictTo d p j) ((restrictTo d p j).background + extra1784 d p U j) := by
  have h : restrictTo d (augment1784 d p U) j =
      swap1598 (restrictTo d p j) (restrictTo d (augment1784 d p U) j).background := by
    simp only [swap1598,restrictTo,project,windows,now,augment1784]
    rfl
  exact h.trans (congrArg (swap1598 (restrictTo d p j)) (background1784 d p U j))

theorem spare1784 : spare d (augment1784 d p U) = spare d p := by
  unfold spare
  rw [restricted1784]
  have he : extra1784 d p U (fun z => Sum.inr (Sum.inr z)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro c _
    exact (congrArg (project d p (fun z => Sum.inr (Sum.inr z)) a c)
      (U.reserve a c)).trans (map_zero _)
  rw [he, add_zero]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Appendix1784
#print axioms Erdos366.Skeleton.Neutral.augment1784
#print axioms Erdos366.Skeleton.Neutral.tapped1784
#print axioms Erdos366.Skeleton.Neutral.separates1784
#print axioms Erdos366.Skeleton.Neutral.geometry1784
#print axioms Erdos366.Skeleton.Neutral.extra1784
#print axioms Erdos366.Skeleton.Neutral.background1784
#print axioms Erdos366.Skeleton.Neutral.restricted1784
#print axioms Erdos366.Skeleton.Neutral.spare1784
