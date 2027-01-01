import C64Shift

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
variable {k m : ℕ} {s : Set ℝ} {x : ℝ}
variable {Z} (B : Frame Z (k+1) m s) {a : Tilt v.resPrime}

theorem block_prime (I : Sector) (h : x ∈ Icc 0 (ceiling v.resPrime (k+1) m)) :
    (kernel (block B I h) (fun _ => p)).cap = x * width s := by
  rw [block,prime_loss,scaled_area B]

theorem joint_kernel (I : Sector) (h : x ∈ Icc 0 (ceiling v.resPrime (k+1) m))
    (ha : a ≠ 0) (hy : nu v.resPrime a ≤ x) :
    (kernel (kernel (block B I h) (coeff Z (k+1) m a)) (fun _ => p)).cap =
      nu v.resPrime a * width s := by
  rw [lower_column B I h ha hy,block_prime]

/-- Spectral 6550–6578. Both annihilators act on the very same bounded probe. -/
theorem two_annihilators (I : Sector) (h : x ∈ Icc 0 (ceiling v.resPrime (k+1) m))
    (ha : a ≠ 0) (hy : nu v.resPrime a ≤ x) (Q : BProbe Z.series I (T Z (k+1)))
    (hq : Q ≤ block B I h) (ht : Q.pull (mult (coeff Z (k+1) m a)) ≤ ⊥)
    (hp : Q.pull (mult (fun _ => p)) ≤ ⊥) :
    Q.cap ≤ nu v.resPrime a * width s := by
  rw [← joint_kernel B I h ha hy]
  exact BProbe.cap_mono ((le_kernel ..).mpr ⟨(le_kernel ..).mpr ⟨hq,ht⟩,hp⟩)

end
end Erdos366.Columns
