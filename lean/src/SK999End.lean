import SK996End
import SK986End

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


open Real Sensor Profile Finset Asymptotic
variable {K U : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype U]
    {κ : ℝ} (L : ScaledModel v κ) (I : Sector) (P : Finset Nat.Primes)
set_option maxHeartbeats 7000000
set_option maxRecDepth 34000

def last999 (b : ℝ) := ⌈b^2⌉₊ - 1

theorem range999 {b : ℝ} (hb : 0 < b) (k : ℕ) :
    k < last999 b + 1 ↔ (k : ℝ) < b^2 := by
  have h : 0 < ⌈b^2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [last999,Nat.sub_add_cancel h,Nat.lt_ceil]

theorem count999 (b : ℝ) :
    log (Nat.card (letters996 P b)) = ∑ p : P, log (size995 p.val b) := by
  rw [card996,Nat.cast_prod]
  exact log_prod fun p _ => Nat.cast_ne_zero.mpr
    (zero_lt_one.trans (Seed.one_lt_q p.val (index995 p.val b))).ne'

theorem fresh999 (h : U → ℝ) :
    tapBill986 L.U I (fun j => letters996 P (L.b j.1)) h =
      Asymptotic.mk L.U (fun j => I.mass * (∑ p : P, log (size995 p.val (L.b j.1))) *
        ∑ k, h k) := by
  unfold tapBill986
  refine congrArg _ (funext fun j => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [count999]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.last999
#print axioms Erdos366.Skeleton.Neutral.range999
#print axioms Erdos366.Skeleton.Neutral.count999
#print axioms Erdos366.Skeleton.Neutral.fresh999
