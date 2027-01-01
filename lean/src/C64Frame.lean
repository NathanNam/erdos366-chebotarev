import C64Energy
import C64Prime
import C64Bracket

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

structure Frame (_Z : ScaledModel v κ) (n m : ℕ) (s : Set ℝ) : Prop where
  pos : 0 < κ
  more : n < m
  band : IsBand s

def ceiling (q : Nat.Primes) (n m : ℕ) : ℝ :=
  (q.val:ℝ)^(m-n) * Real.log q.val

def profile (q : Nat.Primes) (κ : ℝ) (m : ℕ) (s : Set ℝ) (x : ℝ) : ℝ → ℝ :=
  fun r => level s x (((q.val:ℝ)^m / κ)*r)

variable {n m : ℕ} {s : Set ℝ} {x y : ℝ}
variable {Z} (B : Frame Z n m s)

omit [Z.WindowLaws] in
theorem dilation (B : Frame Z n m s) : 0 < (p:ℝ)^m / κ :=
  div_pos (pow_pos (one_pos.trans (prime_gt _)) _) B.pos

omit [Z.WindowLaws] in
theorem fit (B : Frame Z n m s) (h : x ∈ Icc 0 (ceiling v.resPrime n m)) :
    Fits Z n (profile v.resPrime κ m s x) := by
  have hd := dilation B
  refine ⟨(level_window B.band h.1).dilate hd,?_⟩
  intro r hr
  unfold profile
  rw [sub_zero]
  apply le_of_mul_le_mul_left _ hd
  rw [← mul_assoc]
  refine (level_energy s h.1 _ (mul_pos hd hr)).trans (h.2.trans ?_)
  have hp : 0 < (p:ℝ) := one_pos.trans (prime_gt _)
  unfold ceiling
  rw [pow_sub₀ _ hp.ne']
  · exact le_of_eq (by field_simp [B.pos.ne'])
  · exact B.more.le

omit [Z.WindowLaws] in
theorem scaled_area (B : Frame Z n m s) (x : ℝ) :
    (∫ r, profile v.resPrime κ m s x r ∂logHaar) = x * width s := by
  unfold profile
  rw [logHaar_integral_mul (dilation B),area B.band]

def block (B : Frame Z n m s) (I : Sector) (h : x ∈ Icc 0 (ceiling v.resPrime n m)) :=
  master Z I (fit B h)

theorem block_cap (I : Sector) (h : x ∈ Icc 0 (ceiling v.resPrime n m)) :
    (block B I h).cap = n * (x * width s) := by
  rw [block,capacity,scaled_area B]

theorem block_mono (I : Sector) (h : x ∈ Icc 0 (ceiling v.resPrime n m))
    (g : y ∈ Icc 0 (ceiling v.resPrime n m)) (hy : y ≤ x) :
    block B I g ≤ block B I h :=
  fit_mono Z I _ _ fun _ hr => level_mono s hy _ (mul_pos (dilation B) hr)

end
end Erdos366.Columns
