import CA77Basis
namespace Erdos366.CoordinateGate
noncomputable section
open Erdos366.RingGate
set_option autoImplicit false
set_option maxHeartbeats 3600000
open scoped Classical
variable {R : Type} [CommRing R] {b : ℕ}

theorem single_read (hb : 0 < b) (δ : R) (k j : Fin b) (a : R) :
    coeff hb δ k (base b δ a * root b δ ^ j.val) = if k = j then a else 0 := by
  let x : Fin b → R := fun i => if i = j then a else 0
  have e : vector b δ x = base b δ a * root b δ ^ j.val := by
    unfold vector
    rw [Finset.sum_eq_single j]
    · simp [x]
    · intro i _ h
      simp [x,h]
    · simp
  rw [← e,read_vector]

/-- Each pair goes to exactly one coordinate, with at most one reduction. -/
def factor (δ : R) (k i j : Fin b) : R :=
  if i.val+j.val = k.val then 1 else if i.val+j.val = b+k.val then δ else 0

theorem pair_read (hb : 0 < b) (δ : R) (k i j : Fin b) (x y : R) :
    coeff hb δ k ((base b δ x * root b δ ^ i.val) * (base b δ y * root b δ ^ j.val)) =
    factor δ k i j * (x*y) := by
  rw [mul_mul_mul_comm,← map_mul,← pow_add]
  by_cases h : i.val + j.val < b
  · let r : Fin b := ⟨_,h⟩
    have eq : (k=r) ↔ i.val+j.val=k.val := by simp [r,Fin.ext_iff,eq_comm]
    rw [single_read hb δ k r]
    simp [factor,eq,show i.val+j.val ≠ b+k.val by omega]
  · let r : Fin b := ⟨i.val+j.val-b,by omega⟩
    have eq : (k=r) ↔ i.val+j.val=b+k.val := by rw [Fin.ext_iff]; dsimp [r]; omega
    have red : root b δ ^ (i.val+j.val) = base b δ δ * root b δ ^ r.val := by
      rw [← root_power,← pow_add]
      exact congrArg _ (by dsimp [r]; omega : i.val+j.val = b+r.val)
    rw [red,← mul_assoc,← map_mul,single_read]
    simp [factor,eq,show i.val+j.val ≠ k.val by omega,mul_comm (x*y) δ]

theorem coeff_product (hb : 0 < b) (δ : R) (k : Fin b) (x y : Extension b δ) :
    coeff hb δ k (x*y) = ∑ i, ∑ j, factor δ k i j * (coeff hb δ i x * coeff hb δ j y) := by
  obtain ⟨u,rfl⟩ := (complete_basis hb δ).2 x
  obtain ⟨w,rfl⟩ := (complete_basis hb δ).2 y
  simp only [read_vector]
  unfold vector
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,pair_read]
  exact Finset.sum_comm

end
end Erdos366.CoordinateGate
