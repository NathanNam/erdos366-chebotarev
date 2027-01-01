import C64Frame
import C64Sharp

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366.Jet.L62
variable {n m : ℕ} {s : Set ℝ} {x y : ℝ}
variable {Z} (B : Frame Z n m s)
variable {a : Tilt v.resPrime}

def coeff (Z : ScaledModel v κ) (n m : ℕ) (a : Tilt v.resPrime) :=
  bracket Z n (sharp v.resPrime m a)

omit [Z.WindowLaws] in
theorem remaining (h : x ∈ Icc 0 (ceiling v.resPrime n m)) (hy : y ≤ x) (hy' : 0 ≤ y) :
    x-y ∈ Icc 0 (ceiling v.resPrime n m) :=
  ⟨sub_nonneg.mpr hy,(sub_le_self x hy').trans h.2⟩

theorem block_pull (I : Sector) (h : x ∈ Icc 0 (ceiling v.resPrime n m))
    (ha : a ≠ 0) (hy : nu v.resPrime a ≤ x) :
    (block B I h).pull (mult (coeff Z n m a)) =
      block B I (remaining h hy (height_nonneg _ _)) := by
  apply pull_bracket Z B.pos I _ _ (sharp_norm _ _ _) (sharp_ne _ _ ha)
  intro r hr
  unfold profile
  rw [level_shift _ (height_nonneg _ _) hy _ (mul_pos (dilation B) hr)]
  congr 2
  have hp : 0 < (p:ℝ) := one_pos.trans (prime_gt _)
  rw [sharp_height v.resPrime m]
  field_simp [B.pos.ne']

theorem block_killed (I : Sector) (h : nu v.resPrime a ∈ Icc 0 (ceiling v.resPrime n m))
    (ha : a ≠ 0) :
    (block B I h).pull (mult (coeff Z n m a)) = ⊥ := by
  rw [block_pull B I h ha le_rfl,← BProbe.cap_eq_zero,block_cap,sub_self,zero_mul,mul_zero]

theorem lower_column (I : Sector) (h : x ∈ Icc 0 (ceiling v.resPrime n m))
    (ha : a ≠ 0) (hy : nu v.resPrime a ≤ x) :
    kernel (block B I h) (coeff Z n m a) =
      block B I (show nu v.resPrime a ∈ Icc 0 (ceiling v.resPrime n m) from
        ⟨height_nonneg _ _,hy.trans h.2⟩) := by
  apply kernel_eq _ _ _ (block_mono B I _ _ hy) (block_killed B I _ ha).le
  rw [block_pull B I h ha hy,block_cap,block_cap,block_cap]
  ring

end
end Erdos366.Columns
