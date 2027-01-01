import SK1682End
import SK1681End
import SK1571End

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
open scoped BigOperators NumberField
open Real Module
set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
omit [IsGalois ℚ E]

theorem lower1684 (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ) (hp : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ {cap W : ℝ} (t : List (Move1493Wide d G cap))
      (q : Array1497Wide d p₀ t W) (F : ℝ) {I : Type} (ι : I → Alphabet d) z σ,
      F - (loss1571 d + 2) * (G:ℝ)^5 ≤ span1682 d p₀ t q F ι z σ := by
  filter_upwards [factors1544 d p₀, logs1571 d pr p₀ hp, reserve1571 d pr p₀ hp,
    eventually_ge_atTop 1] with G bounds logs reserve hg cap W t q F I ι z σ
  let A := loss1571 d + 1
  have hA : 0 ≤ A := by unfold A loss1571; positivity
  have h1 : 1 ≤ A := le_add_of_nonneg_left (by unfold loss1571; positivity)
  have each (k : Fin (G-1)) :
      -(A * (G:ℝ)^4) ≤ localDepth1557 (pastRows1682 d t k)
        (massTable1557 d p₀ t (.inl k)) (key1656 d p₀ t q z.1 k) σ := by
    by_cases hk : k.val < t.length
    · have hl : k.val < t.reverse.length := by simpa using hk
      let m := t.reverse[k.val]
      simp only [pastRows1682,massTable1557,Sum.elim_inl,past1497,List.getElem?_eq_getElem hl,
        ite_eq_left hk,Option.map_some,Option.getD_some]
      refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
        (show loss1571 d ≤ A from le_add_of_nonneg_right zero_le_one) (by positivity))) ?_
      exact localLower1571 d m.M _ bounds.1 m.size m.basis bounds.2
        (fun c => (logs c).1) (fun c => (logs c).2) _ σ
    · have hl : t.reverse.length ≤ k.val := by simpa using not_lt.mp hk
      simp only [pastRows1682,massTable1557,Sum.elim_inl,past1497,List.getElem?_eq_none hl,
        ite_eq_right hk,Option.map_none,Option.getD_none,key1656,Function.comp_apply]
      rw [localReserve1681]
      split
      · exact neg_le_neg (reserve.trans (le_mul_of_one_le_left (by positivity) h1))
      · exact neg_nonpos.mpr (by positivity)
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun k _ => each k
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg] at hs
  have count : ((G-1:ℕ):ℝ) ≤ (G:ℝ) := by exact_mod_cast Nat.sub_le G 1
  have sub := mul_le_mul_of_nonneg_right count (show 0 ≤ A * (G:ℝ)^4 by positivity)
  have hpow := pow_le_pow_right₀ (show 1 ≤ (G:ℝ) by exact_mod_cast hg) (by decide : 4 ≤ 5)
  unfold A at hs sub
  unfold span1682 pastDepth1682
  linarith only [sub,hs,hpow,(logs (ι z.2)).2]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lower1684
