import C64Literal
import C64Joint
import U68Probe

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

theorem saturate (I : Sector) (k : ℕ) (h : Fits Z (k+1) f)
    {s : Set ℝ} (hi : Inside p s) (hs : ∀ r, 0 < r → r ∉ s → f r = 0) :
    ((master Z I h).pull (literal Z (k+1))).cap = (master Z I h).cap := by
  let P := (master Z I h).pull (literal Z (k+1))
  let A := ∫ r, f r ∂logHaar
  have hz (j : Z.ι) : (p : ZMod (p^(k+1)))^(k+1) = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_self]
  have hd := drops P (pull_nat P p) (A := A) k (by
    rw [stage_killed P hz,BProbe.cap_bot,sub_zero]
    exact literal_last Z I k h hi hs)
  refine le_antisymm (BProbe.cap_pull_le _ _) ?_
  rw [capacity,Nat.cast_succ,add_mul,one_mul]
  change k * A + A ≤ P.cap
  linarith [hd.1,hd.2]

variable {k m : ℕ} {s : Set ℝ} {x : ℝ}
variable {Z} (B : Frame Z (k+1) m s)

theorem literal_block (I : Sector) (h : x ∈ Icc 0 (ceiling v.resPrime (k+1) m))
    (hi : Inside p s) :
    ((block B I h).raw.pull 0 (literal Z (k+1))).cap 0 = (block B I h).raw.cap 0 := by
  have he := saturate Z I k (fit B h) (hi.dilate (dilation B))
    (fun r _ hr => indicator_of_notMem (show ((p:ℝ)^m / κ)*r ∉ s from hr) (fun u => x / u))
  rw [Probe.cap_zero,Probe.cap_zero,← BProbe.raw_pull,← BProbe.scale_cap,← BProbe.scale_cap]
  exact congrArg _ he

theorem literal_supply (I : Sector) (h : x ∈ Icc 0 (ceiling v.resPrime (k+1) m))
    (hi : Inside p s) (P Q : BProbe Z.series I (T Z (k+1)))
    (hp : P ≤ block B I h) (hq : Q ≤ block B I h) :
    Erdos366.Jets.Supplies (P.pull (literal Z (k+1))).raw (Q.pull (literal Z (k+1))).raw ↔
    Erdos366.Jets.Supplies P.raw Q.raw :=
  Erdos366.Jets.pull_supply _ (literal_block B I h hi) P.floor hp Q.floor hq

end
end Erdos366.Columns
