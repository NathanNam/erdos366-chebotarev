import SK1681End
import SK1682End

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


open Finset Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
omit [IsGalois ℚ E]

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (F : ℝ)

def owed1683 (α : Fin q.p.A) (k : Fin (G-1)) :=
  if k.val < t.length then deduction d (pastRows1682 d t k) (key1656 d p₀ t q α k) else 0

theorem single1683 (α : Fin q.p.A) (k : Fin (G-1)) :
    (∑ σ : E →+* ℂ, localDepth1557 (pastRows1682 d t k)
       (massTable1557 d p₀ t (.inl k)) (key1656 d p₀ t q α k) σ) =
      prices1497Wide d p₀ t k (q.word α k) + owed1683 d p₀ t q α k := by
  rw [totalLocal1557]
  by_cases hk : k.val < t.length
  · have hl : k.val < t.reverse.length := by simpa using hk
    simp only [pastRows1682,prices1497Wide,owed1683,massTable1557,Sum.elim_inl,key1656,
      Function.comp_apply,ite_eq_left hk,past1497,List.getElem?_eq_getElem hl,
      Option.map_some,Option.getD_some,selectedWidth187,sub_add_cancel]
  · have hl : t.reverse.length ≤ k.val := by simpa using (not_lt.mp hk)
    simp only [pastRows1682,prices1497Wide,owed1683,massTable1557,Sum.elim_inl,key1656,
      Function.comp_apply,ite_eq_right hk,past1497,List.getElem?_eq_none hl,
      Option.map_none,Option.getD_none,add_zero]
    exact reserve1681 d p₀ G (q.word α k)

theorem history1683 (α : Fin q.p.A) :
    ∑ σ : E →+* ℂ, pastDepth1682 d p₀ t q α σ =
      (∑ k, prices1497Wide d p₀ t k (q.word α k)) + ∑ k, owed1683 d p₀ t q α k := by
  unfold pastDepth1682
  rw [sum_comm,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => single1683 d p₀ t q α k

theorem balance1683 {I : Type} [Fintype I] (ι : I → Alphabet d)
    (h : ℝ) (pr : Finset Nat.Primes) (l : ℕ) (z : Fin q.p.A × I) :
    (∑ σ : E →+* ℂ, (span1682 d p₀ t q F ι z σ + h - Real.log (modulus pr l) + Real.log 2 + 7)) =
      (asFactors1497Wide d p₀ pr t q).width l z.1 +
        (Module.finrank ℚ E:ℝ) * Real.log (factors (scaledMass d) (reserveDepth d p₀ G) (ι z.2)) +
        (Module.finrank ℚ E:ℝ)*(h+Real.log 2+7) + (Module.finrank ℚ E:ℝ)*(F-W) +
        ∑ k, owed1683 d p₀ t q z.1 k := by
  have card : Fintype.card (E →+* ℂ) = Module.finrank ℚ E :=
    (Fintype.card_congr (RingHom.equivRatAlgHom E ℂ)).trans (AlgHom.card ℚ E ℂ)
  have hw : (asFactors1497Wide d p₀ pr t q).width l z.1 =
      (Module.finrank ℚ E:ℝ)*(W - Real.log (modulus pr l)) +
        ∑ k, prices1497Wide d p₀ t k (q.word z.1 k) := rfl
  rw [hw]
  simp only [span1682,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,card,nsmul_eq_mul,
    history1683]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.owed1683
#print axioms Erdos366.Skeleton.Neutral.single1683
#print axioms Erdos366.Skeleton.Neutral.history1683
#print axioms Erdos366.Skeleton.Neutral.balance1683
