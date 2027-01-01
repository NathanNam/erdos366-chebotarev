import SK1557Data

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
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
    (q : Array1497Wide d p₀ t W) (i : Move1493Wide d G cap)
    (z : Fin q.p.A × Fin (Count d)) (F : ℝ)

omit [IsGalois ℚ E] in
theorem balance1557 (pr : Finset Nat.Primes) (l : ℕ) (ht : t.length = G-1) :
    (∑ σ : E →+* ℂ, depth1557 d p₀ t q i z F σ) -
        (Module.finrank ℚ E:ℝ) * Real.log (modulus pr l) =
      (asFactors1497Wide d p₀ pr t q).width l z.1 +
        selectedWidth187 d p₀ G i.M z.2 + (Module.finrank ℚ E:ℝ) * (F-W) +
        ∑ k, deduction d (matrix1557 d t i k) (row1557 d p₀ t q z k) := by
  let fee (k : slots1557 G) :=
    gamma (matrix1557 d t i k) (massTable1557 d p₀ t k) (· < ·) (row1557 d p₀ t q z k)
  let tax (k : slots1557 G) := deduction d (matrix1557 d t i k) (row1557 d p₀ t q z k)
  have old (k : Fin (G-1)) :
      fee (.inl k) - tax (.inl k) = prices1497Wide d p₀ t k (q.word z.1 k) := by
    have hk := k.isLt.trans_eq ht.symm
    have lim : k.val < t.reverse.length := by simpa using hk
    simp only [fee,tax,matrix1557,massTable1557,Sum.elim_inl,ite_eq_left hk,
      prices1497Wide,past1497,List.getElem?_eq_getElem lim,Option.map_some,Option.getD_some]
    rfl
  have now : fee (.inr ()) - tax (.inr ()) = selectedWidth187 d p₀ G i.M z.2 := rfl
  have ht₀ : (∑ k, fee k) - ∑ k, tax k =
      (∑ k, prices1497Wide d p₀ t k (q.word z.1 k)) + selectedWidth187 d p₀ G i.M z.2 := by
    rw [← Finset.sum_sub_distrib,Fintype.sum_sum_type,Fintype.sum_unique (fun _ : Unit => _)]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => old k) now
  rw [depthSum1557]
  change (Module.finrank ℚ E:ℝ)*F + (∑ k, fee k) - _ =
    ((Module.finrank ℚ E:ℝ)*(W - Real.log (modulus pr l)) +
      ∑ k, prices1497Wide d p₀ t k (q.word z.1 k)) + _ + _ + ∑ k, tax k
  linarith only [ht₀]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.balance1557
