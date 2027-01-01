import BP78Prefix

namespace Erdos366.CollisionGate
open Finset Matrix Erdos366.RingGate.Projection
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] {b r : ℕ}

def readRow (hr : r ≤ b) (g : Seed F b) (x : Fin b → F) := first hr (g.val *ᵥ x)

theorem hit_eq (hr : r ≤ b) (g : Seed F b) (x y : Fin b → F) :
    hit (readRow hr g x) (readRow hr g y) = zeroTest hr (action F b g (x-y)) := by
  unfold hit readRow zeroTest
  simp only [action_apply,Matrix.mulVec_sub,first_sub,sub_eq_zero]
  split <;> simp_all

def ratio (q : ℕ) (b r : ℕ) : ℝ := ((q:ℝ)^(b-r)-1) / ((q:ℝ)^b-1)

theorem denom_pos {q : ℕ} (hq : 1 < q) (hb : 0 < b) : 0 < (q:ℝ)^b - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast hq) hb.ne')

theorem ratio_nonneg {q : ℕ} (hq : 1 < q) (hb : 0 < b) (r : ℕ) : 0 ≤ ratio q b r :=
  div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by exact_mod_cast hq.le))) (denom_pos hq hb).le

theorem savings {q : ℕ} (hq : 1 < q) (hb : 0 < b) (hr : r ≤ b) :
    (q:ℝ)^r * ratio q b r ≤ 1 := by
  rw [ratio,← mul_div_assoc,div_le_iff₀ (denom_pos hq hb),one_mul,
    mul_sub,← pow_add,Nat.add_sub_of_le hr,mul_one]
  exact sub_le_sub_left (one_le_pow₀ (by exact_mod_cast hq.le)) _

variable [Fintype F]

theorem single_count (hb : 0 < b) (hr : r ≤ b) {x y : Fin b → F} (h : x ≠ y) :
    (∑ g : Seed F b, hit (readRow hr g x) (readRow hr g y)) =
      Fintype.card (Seed F b) * ratio (Fintype.card F) b r := by
  simp only [hit_eq]
  change total (zeroTest hr) (x-y) = _
  rw [ratio,← mul_div_assoc,eq_div_iff (denom_pos Fintype.one_lt_card hb).ne',mul_comm]
  have e := orbit_count (zeroTest hr) (sub_ne_zero.mpr h)
  rwa [kernel_sum,at_zero] at e

end
end Erdos366.CollisionGate
