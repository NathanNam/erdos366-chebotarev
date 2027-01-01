import SK1509Word
import DE12Path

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


open Global366.GainLink.Packet
open Erdos366.Paths
set_option maxHeartbeats 3400000
set_option maxRecDepth 19000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493 d G cap))
  (x₀ : Move1493 d G cap)
  (q : Array1497 d p₀ t W) (r : Array1497 d p₀ (x₀::t) W)

def word1509 (z : Fin q.p.A × Alphabet d) : Fin G → Alphabet d :=
  put1509 t.length (q.word z.1) z.2

def picks1509 (j : Fin (G^2)) : Picks G :=
  fun z => (t.reverse[z.val]?.map Move1493.j).getD j

omit [IsGalois ℚ E] in
theorem oldPicks1509 (j : Fin (G^2)) (z : Fin G) (hz : z.val < (x₀::t).length) :
    picks1509 d t x₀.j z = picks1509 d (x₀::t) j z := by
  simp only [List.length_cons] at hz
  unfold picks1509
  rw [List.reverse_cons]
  by_cases h : z.val = t.length
  · rw [h,List.getElem?_eq_none (by simp),List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_append_left (by rw [List.length_reverse]; omega)]
    have h' : z.val < t.reverse.length := by rw [List.length_reverse]; omega
    rw [List.getElem?_eq_getElem h']
    rfl

omit [IsGalois ℚ E] in
theorem newPick1509 (j : Fin (G^2)) (z : Fin G) (hz : z.val = t.length) :
    picks1509 d t j z = j := by
  unfold picks1509
  rw [hz,List.getElem?_eq_none (by simp)]
  rfl

omit [IsGalois ℚ E] in
theorem alignWords1509 (hx : (x₀::t).length < G) :
  let j := vacant1498 d t x₀ hx
  let J := Part1498 (Alphabet d) j
  ∀ (e : Fin q.p.A × Alphabet d ≃ Alphabet d × J)
    (f : Fin r.p.A × Alphabet d ≃ Alphabet d × J),
    (∀ z, (e z).1 = q.word z.1 j ∧ (∀ i, (e z).2.1 i = q.word z.1 i.val) ∧ (e z).2.2 = z.2) →
    (∀ z, (f z).1 = z.2 ∧ (∀ i, (f z).2.1 i = r.word z.1 i.val) ∧ (f z).2.2 = r.word z.1 j) →
    ∀ z, word1509 d p₀ t q (e.symm z) = word1509 d p₀ (x₀::t) r (f.symm z) ∧
      word1509 d p₀ t q (e.symm z) ⟨(x₀::t).length,hx⟩ = z.1 := by
  intro j J e f he hf z
  have hu := he (e.symm z)
  have hv := hf (f.symm z)
  rw [e.apply_symm_apply] at hu
  rw [f.apply_symm_apply] at hv
  have h : word1509 d p₀ t q (e.symm z) = word1509 d p₀ (x₀::t) r (f.symm z) :=
    putSwap1509 j _ _ _ _
      (fun i hi => (hu.2.1 ⟨i,hi⟩).symm.trans (hv.2.1 ⟨i,hi⟩))
      (hv.2.2.symm.trans hu.2.2) (hu.1.symm.trans hv.1)
  refine ⟨h,?_⟩
  rw [h]
  exact (putHere1509 ⟨(x₀::t).length,hx⟩ _ _).trans hv.1.symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.word1509
#print axioms Erdos366.Skeleton.Neutral.picks1509
#print axioms Erdos366.Skeleton.Neutral.oldPicks1509
#print axioms Erdos366.Skeleton.Neutral.newPick1509
#print axioms Erdos366.Skeleton.Neutral.alignWords1509
