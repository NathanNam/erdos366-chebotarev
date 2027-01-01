import SK1502End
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


open Erdos366.SingleRuns Erdos366.Paths Erdos366.LinearGate
set_option maxRecDepth 15000

omit [IsGalois ℚ E] in
theorem shares1520 :
    ∀ᶠ G : ℕ in atTop, ∀ l, |Real.log (share d l)| ≤ (G:ℝ)/2 := by
  apply Filter.eventually_all.mpr
  intro l
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (|Real.log (share d l)| * 2))] with G hG
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr hG

omit [IsGalois ℚ E] [Fintype L] in
theorem stride1520 {k e : ℕ} {C : ℝ} (B : Board L E G k e)
    (hg : 0 < G) (hc : Caps B C) : (stride B : ℝ) ≤ C := by
  let a : Fin G := ⟨0,hg⟩
  let b : Fin (G^2) := ⟨0,pow_pos hg _⟩
  have hm : 1 ≤ (finish B 0 a b).length :=
    List.length_pos_of_ne_nil (hc.full a 0 b)
  have hs : stride B = Erdos366.SingleRuns.count B 0 + 1 := by
    simp only [stride,Erdos366.SingleRuns.count,Fin.val_zero,Nat.sub_zero]
  rw [hs,Nat.cast_add]
  exact (add_le_add_right (Nat.cast_le.mpr hm) _).trans (hc.size a 0 b)

theorem cutoff1520 {cap : ℝ} (hg : 2 ≤ (G:ℝ)) (hp : cap ≤ G) :
    (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G := by
  have h : 1 ≤ (G:ℝ) := one_le_two.trans hg
  have h₂ : (G:ℝ)*cap ≤ (G:ℝ)^6 := by
    refine (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg G)).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ h (by decide)
  calc
    _ ≤ (G:ℝ)^6 + (G:ℝ)^6 := add_le_add_right h₂ _
    _ = (G:ℝ)^6 * 2 := (mul_two _).symm
    _ ≤ (G:ℝ)^6 * G := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (G:ℝ)^7 := (pow_succ _ 6).symm
    _ ≤ testTop G := pow_le_pow_right₀ h (by decide : 7 ≤ 250)

theorem logBound1520 {C : ℝ} {k : ℕ} (hc : 1 ≤ C)
    (h : (k:ℝ)+3 ≤ Real.log G) :
    Erdos366.GroupOrder.top k (Real.log G) ≤ C * (Real.log G)^9 := by
  have h₁ : 1 ≤ Real.log G := by linarith only [h,Nat.cast_nonneg (α:=ℝ) k]
  refine le_trans ?_ (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans h₁) 9) hc)
  unfold Erdos366.GroupOrder.top
  rw [pow_succ _ 8]
  have h₂ : 1 ≤ (Real.log G)^8 := one_le_pow₀ h₁
  have h₃ := mul_le_mul_of_nonneg_left h (zero_le_one.trans h₂)
  linarith only [h₂,h₃]

theorem height1520 {C : ℝ} {N : ℕ} (hg : 20 ≤ (G:ℝ)) (hc : 1 ≤ C) (hn : N ≤ G) :
    heightAt (5*(G:ℝ)^100) (G*N) ≤ C*(G:ℝ)^103 := by
  have h : 1 ≤ (G:ℝ) := (by norm_num : (1:ℝ) ≤ 20).trans hg
  have h₂ : ((G*N : ℕ):ℝ) + 1 ≤ 2 * (G:ℝ)^2 := by
    rw [Nat.cast_mul,two_mul]
    refine add_le_add ?_ (one_le_pow₀ h)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (Nat.cast_nonneg G)
  unfold Erdos366.Paths.heightAt
  calc
    _ ≤ 2 * (5*(G:ℝ)^100) * (2*(G:ℝ)^2) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (G:ℝ)^102 * 20 := by ring
    _ ≤ (G:ℝ)^102 * G := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (G:ℝ)^103 := (pow_succ _ 102).symm
    _ ≤ C * (G:ℝ)^103 := le_mul_of_one_le_left (by positivity) hc

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shares1520
#print axioms Erdos366.Skeleton.Neutral.stride1520
#print axioms Erdos366.Skeleton.Neutral.cutoff1520
#print axioms Erdos366.Skeleton.Neutral.logBound1520
#print axioms Erdos366.Skeleton.Neutral.height1520
