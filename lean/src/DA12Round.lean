import DA12Grid

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

/-- The endpoint m is admitted for periods slightly longer than τ m. -/
theorem digit {x τ ξ R : ℝ} {m : ℕ} (ht : 0 < τ) (hs : ξ < τ)
    (near : |R - τ*m| ≤ ξ) (hx : 0 ≤ x) (hu : x < R) :
    ⌊x/τ⌋₊ ≤ m ∧ |τ*(⌊x/τ⌋₊:ℝ) - x| < τ := by
  have lo := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hx ht.le))
  have hi := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (x/τ))
  constructor
  · have e : (⌊x/τ⌋₊:ℝ) < ↑m+1 := by
      apply lt_of_mul_lt_mul_right _ ht.le
      nlinarith only [lo,hu,(abs_le.mp near).2,hs]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast e)
  · exact abs_lt.mpr ⟨by linarith only [hi],by linarith only [lo,ht]⟩

theorem phase_error {x τ ξ R : ℝ} {q m n a B : ℕ}
    (h : n = a+q*m) (hq : q ≤ B) (near : |R - τ*m| ≤ ξ)
    (fine : |τ*a - x| < τ) (small : (B:ℝ)*ξ ≤ τ) :
    |τ*n - (x + q*R)| < 2*τ := by
  have hq' : (q:ℝ) ≤ B := by exact_mod_cast hq
  have he : |(q:ℝ) * (R - τ*m)| ≤ τ := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg q)]
    exact (mul_le_mul hq' near (abs_nonneg _) (Nat.cast_nonneg B)).trans small
  rw [h,Nat.cast_add,Nat.cast_mul]
  obtain ⟨l,r⟩ := abs_le.mp he
  obtain ⟨u,v⟩ := abs_lt.mp fine
  exact abs_lt.mpr ⟨by linarith only [r,u],by linarith only [l,v]⟩

/-- Fixed disjoint slots leave more than one whole CRT period between
any two choices. There is also a full period before the first choice. -/
theorem stride {H M : ℕ} {r : Fin H → ℕ} (h : ∀ j, r j < M) :
    let n := fun j : Fin H => 2*(j.val+1)*M+r j
    (∀ j, M < n j ∧ n j < (2*H+1)*M) ∧
      ∀ j l, j < l → n j + M < n l := by
  dsimp only
  constructor
  · intro j
    have h1 := Nat.mul_le_mul_right M (show 1 ≤ 2*(j.val+1) by omega)
    have h2 := Nat.mul_le_mul_right M (show 2*(j.val+1) ≤ 2*H by omega)
    constructor <;> nlinarith only [h j,h1,h2,Nat.zero_le (r j),Nat.zero_le (j.val*M)]
  · intro j l hj
    have h1 := Nat.mul_le_mul_right M (show 2*(j.val+1)+2 ≤ 2*(l.val+1) by omega)
    nlinarith only [h j,h1,Nat.zero_le (r l)]

end
end Erdos366.Phases
