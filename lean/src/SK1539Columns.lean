import SK1531End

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
open scoped BigOperators
set_option maxHeartbeats 5200000
variable (p₀ : ℕ → ℕ) {cap W : ℝ}
  (q : Array1497Wide d p₀ ([] : List (Move1493Wide d G cap)) W)

omit [IsGalois ℚ E] in
theorem emptyMix1539 :
    (prime1498Wide d p₀ [] q).p.mix = 1 := by
  apply Matrix.ext
  intro i j
  change (∏ k, grid1498Wide d ([] : List (Move1493Wide d G cap)) k
    (q.word i k) (q.word j k)) = _
  by_cases e : i = j
  · subst j
    simp [grid1498Wide,past1497]
  have hw : ¬ ∀ k, q.word i k = q.word j k := fun h => e (q.word.injective (funext h))
  obtain ⟨k,hk⟩ := not_forall.mp hw
  rw [Matrix.one_apply,ite_eq_right e]
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  simp [grid1498Wide,past1497,hk]

omit [IsGalois ℚ E] in
theorem firstReads1539 (p : Plan d G) (hm : p.mix = 1) :
    reads1498 (XZ d p) (reserveRows187 d) (reserveOrder187 d).symm
      (Equiv.prodComm (Fin p.A) (Alphabet d)) (1 : Matrix (Fin p.A) (Fin p.A) (𝓞 E)) := by
  apply block1498
  rintro ⟨a,i⟩ ⟨b,j⟩
  change p.mix a b * reserveRows187 d ((reserveOrder187 d).symm i) j =
    if i = j then (1 : Matrix (Fin p.A) (Fin p.A) (𝓞 E)) a b else 0
  rw [hm]
  simp only [reserveRows187,Matrix.of_apply,Equiv.apply_symm_apply]
  split <;> simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.emptyMix1539
#print axioms Erdos366.Skeleton.Neutral.firstReads1539
