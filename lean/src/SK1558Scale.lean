import SK1547End
import SK1552End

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


open Erdos366.QuotientTerm Global366.GainLink.Packet
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.DigitLifts
open Erdos366.GroupOrder
open scoped BigOperators NumberField
open Real Module
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem scale1558 (seq : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
      1 ≤ (G:ℝ)^10 ∧ log (fieldCost E) ≤ (G:ℝ)^10 ∧ top (symbols1518 d) (log G) ≤ (G:ℝ)^10 ∧
      eta1547 E C G ≤ 1 ∧
      ∀ (s : Signs G (symbols1518 d)) (N : ℕ), N ≤ G → ∀ (i : L) (t₀ : Fin (G+1)),
      heightAt ((G:ℝ)^10) (clock r.B s N) ≤
        share d i * (baseWidth1514 d pr p₀ G - (t₀.val:ℝ) * reserveDepth d p₀ G)
    := by
  have hs : ∀ᶠ G : ℕ in atTop, ∀ i : L, 8 / share d i ≤ (G:ℝ) :=
    eventually_all.mpr fun i =>
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  have wid := widthScale1497 d p₀ pr seq (baseWidth1514 d pr p₀)
    (initial1514 d pr p₀ seq).1 (1/2) (by norm_num)
  filter_upwards [hs,wid,tiny1547 E 1 C,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (log (fieldCost E)))]
    with G hshare width tiny hG hC hF r
  have hg : 1 ≤ (G:ℝ) := by exact_mod_cast hG
  have hgc : 0 < (G:ℝ) := zero_lt_one.trans_le hg
  refine ⟨one_le_pow₀ hg, hF.trans (le_self_pow₀ hg (by decide)),
    r.cond.poly.trans (Erdos366.UniformStep.poly_bound hg (zero_le_one.trans r.cond.one) hC 9),
    ?_,?_⟩
  · have ht := tiny 1 ⟨zero_le_one, one_le_pow₀ hg⟩
    rw [one_mul,one_mul] at ht
    exact ht.trans (div_le_self zero_le_one (one_le_pow₀ hg))
  intro s N hN i t₀
  have hw : ((G:ℝ)^100 / 2) ≤ baseWidth1514 d pr p₀ G - (t₀.val:ℝ) * reserveDepth d p₀ G := by
    have lo := width (baseWidth1514 d pr p₀ G - (t₀.val:ℝ) * reserveDepth d p₀ G) (by
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ t₀.isLt))
        (abs_nonneg _))
    have h := (abs_le.mp lo).1
    have h' := (le_div_iff₀ (pow_pos hgc 100)).mp (le_sub_iff_add_le.mp h)
    linarith only [h']
  have ht : (clock r.B s N:ℝ) ≤ (G:ℝ)^2 := by
    have a : (clock r.B s N:ℝ) ≤ (N:ℝ) * stride r.B := by
      exact_mod_cast time_limit r.B s N
    rw [sq]
    exact a.trans (mul_le_mul (Nat.cast_le.mpr hN) ((stride1520 r.B hG r.caps).trans hC)
      (Nat.cast_nonneg _) hgc.le)
  have hs₀ := posShare1502 d i
  have hl : 8 ≤ (G:ℝ) * share d i := (div_le_iff₀ hs₀).mp (hshare i)
  calc
    heightAt ((G:ℝ)^10) (clock r.B s N) ≤ 2*(G:ℝ)^10 * ((G:ℝ)^2 + (G:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add ht (one_le_pow₀ hg)) (by positivity)
    _ = 8 * ((G:ℝ)^12 / 2) := by ring
    _ ≤ ((G:ℝ) * share d i) * ((G:ℝ)^12 / 2) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = share d i * ((G:ℝ)^13 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (pow_le_pow_right₀ hg (by norm_num : 13 ≤ 100))
        (by norm_num : (0:ℝ) ≤ 2)).trans hw) hs₀.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scale1558
