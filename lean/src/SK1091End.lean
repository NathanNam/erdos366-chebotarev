import SK1090End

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


open Real PowerPrice 
set_option maxHeartbeats 550000

def sourceFee1091 (C x : ℝ) := max 0 (x * (C + (log x - 1)/2))

theorem normalize1091 {p b : ℝ} (α : ℝ) (hb : 0 < b) (hp : 0 < p) (k : ℕ) :
    pen (p*exp (-2*α)) b k =
      sourceFee1091 (-log (p*exp (-2*α))/2) (k/b) := by
  by_cases h : k = 0
  · simp [h,sourceFee1091]
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [pen,sourceFee1091,log_div hk.ne' hb.ne',
    log_mul hb.ne' (mul_pos hp (exp_pos _)).ne',
    show (k:ℝ) * max 0 (log k - (log b + log (p * exp (-2 * α))) - 1) / (2*b) =
      ((k:ℝ)/(2*b)) * max 0 (log k - (log b + log (p * exp (-2 * α))) - 1) by ring,
    mul_max_of_nonneg _ _ (by positivity : 0 ≤ (k:ℝ)/(2*b)),mul_zero]
  congr 1
  ring

theorem fee1091 {D : Type} (p : ℕ → D → ℝ) (α ε : ℝ) {b : ℝ}
    (hb : 0 < b) (hp : ∀ i, 0 < p 0 i) (i : D) (k : ℕ) :
    charges (p 0) α b ε i k = ε * sourceFee1091 (middle923 p α i) (k/b) := by
  rw [charges,normalize1091 α hb (hp i)]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sourceFee1091
#print axioms Erdos366.Skeleton.Neutral.normalize1091
#print axioms Erdos366.Skeleton.Neutral.fee1091
