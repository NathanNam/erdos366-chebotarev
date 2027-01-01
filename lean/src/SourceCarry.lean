import SourceClip

/-! The binary floor difference and its two prescribed core values.
U+V and U are specified by 1/(M*l) and 1/(M*r). -/
namespace Global366.SlotEnergy.FiniteSource
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem binary (a b : ℝ) :
    ⌊a+b⌋ - ⌊a⌋ - ⌊b⌋ = 0 ∨ ⌊a+b⌋ - ⌊a⌋ - ⌊b⌋ = 1 := by
  have l : ⌊a⌋ + ⌊b⌋ ≤ ⌊a+b⌋ := by
    rw [Int.le_floor]
    push_cast
    exact add_le_add (Int.floor_le _) (Int.floor_le _)
  have h : ⌊a+b⌋ < ⌊a⌋ + ⌊b⌋ + 2 := by
    rw [Int.floor_lt]
    push_cast
    linarith only [Int.lt_floor_add_one a,Int.lt_floor_add_one b]
  omega

def shifted (M j v u : ℝ) : ℤ := ⌊u/(M*v)+(1-j/M)⌋
def carryAt (M j l r u : ℝ) : ℤ :=
  shifted M j l u - shifted M j r u - ⌊u/(M*l)-u/(M*r)⌋

theorem carry_binary (M j l r u : ℝ) :
    carryAt M j l r u = 0 ∨ carryAt M j l r u = 1 := by
  have h := binary (u/(M*r)+(1-j/M)) (u/(M*l)-u/(M*r))
  rw [show u/(M*r)+(1-j/M)+(u/(M*l)-u/(M*r)) =
    u/(M*l)+(1-j/M) by ring] at h
  exact h

theorem shifted_core {M j v u : ℝ} (hm : 2 < M) (hj : 1 ≤ j) (hb : j < M)
    (hv : 1 ≤ v) (hu : 0 ≤ u) (ht : u < M-1) :
    shifted M j v u = if j*v ≤ u then 1 else 0 := by
  have hM : 0 < M := by linarith
  have hV : 0 < v := by linarith
  have h0 : 0 ≤ u/(M*v)+(1-j/M) :=
    add_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hM).mpr hb.le))
  have h2 : u/(M*v)+(1-j/M) < 2 := by
    have a : u/(M*v) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    have b : 0 < j/M := div_pos (by linarith) hM
    linarith
  have h1 : 1 ≤ u/(M*v)+(1-j/M) ↔ j*v ≤ u := by
    rw [show u/(M*v)+(1-j/M) = 1+(u-j*v)/(M*v) by field_simp; ring]
    rw [le_add_iff_nonneg_right, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]
  unfold shifted
  split
  · exact Int.floor_eq_iff.mpr (by push_cast; exact ⟨h1.mpr (by assumption),by linarith⟩)
  · exact Int.floor_eq_iff.mpr (by push_cast; rw [zero_add]; exact ⟨h0,lt_of_not_ge (mt h1.mp (by assumption))⟩)

theorem carry_core {M j l r u : ℝ} (hm : 2 < M) (hj : 1 ≤ j) (hb : j < M)
    (hl : 1 ≤ l) (hr : l < r) (hu : 0 ≤ u) (ht : u < M-1) :
    carryAt M j l r u = if j*l ≤ u ∧ u < j*r then 1 else 0 := by
  have hM : 0 < M := by linarith
  have hL : 0 < l := by linarith
  have hR : 0 < r := by linarith
  have h : ⌊u/(M*l)-u/(M*r)⌋ = 0 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    have t : u/(M*l) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    exact ⟨sub_nonneg.mpr (div_le_div_of_nonneg_left hu (by positivity)
      (mul_le_mul_of_nonneg_left hr.le hM.le)), by linarith [show 0 ≤ u/(M*r) by positivity]⟩
  unfold carryAt
  rw [h, shifted_core hm hj hb hl hu ht, shifted_core hm hj hb (hl.trans hr.le) hu ht]
  have hlt := mul_lt_mul_of_pos_left hr (show 0 < j by linarith)
  split_ifs <;> norm_num <;> grind

end
end Global366.SlotEnergy.FiniteSource
#print axioms Global366.SlotEnergy.FiniteSource.carry_binary
#print axioms Global366.SlotEnergy.FiniteSource.carry_core
