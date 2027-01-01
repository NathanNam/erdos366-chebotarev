import CarryResidue

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000


/-- The floor of the straight path from a down to b. -/
def ramp (k t a b : ℕ) := b + (k-t)*(a-b)/k
def path (k t h l b : ℕ) :=
  if t < k then ramp k t h l else ramp k (t-k) l b

variable {h l b k t : ℕ}

theorem ramp_start (hk : 0 < k) (hbl : b ≤ l) : ramp k 0 l b = l := by
  unfold ramp
  rw [Nat.sub_zero,mul_comm,Nat.mul_div_cancel _ hk]
  omega

theorem ramp_end (k l b : ℕ) : ramp k k l b = b := by
  simp [ramp]

theorem ramp_bounds (hk : 0 < k) (hbl : b ≤ l) (t : ℕ) :
    b ≤ ramp k t l b ∧ ramp k t l b ≤ l := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  have hm : (k-t)*(l-b)/k ≤ k*(l-b)/k := Nat.div_le_div_right (Nat.mul_le_mul_right (l-b) (Nat.sub_le k t))
  have h := ramp_start hk hbl
  unfold ramp at *
  rw [Nat.sub_zero] at h
  omega

theorem add_floor (k u v : ℕ) (hk : 0 < k) : (u+v)/k ≤ u/k + v/k + 1 := by
  have h₁ := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (u/k))
  have h₂ := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (v/k))
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hk]
  simp only [Nat.succ_eq_add_one,add_mul] at *
  omega

theorem ramp_drop (hk : 0 < k) (ht : t < k) (a b : ℕ) :
    ramp k (t+1) a b ≤ ramp k t a b ∧
    ramp k t a b ≤ ramp k (t+1) a b + (a-b)/k + 1 := by
  have h : k-t = k-(t+1)+1 := by omega
  have he : (k-t)*(a-b) = (k-(t+1))*(a-b) + (a-b) := by rw [h,add_mul,one_mul]
  unfold ramp
  rw [he]
  exact ⟨Nat.add_le_add_left (Nat.div_le_div_right (Nat.le_add_right _ _)) _,
    by have := add_floor k ((k-(t+1))*(a-b)) (a-b) hk; omega⟩

theorem front (hk : 0 < k) (hbl : b ≤ l) (ht : t ≤ k) (h : ℕ) :
    path k t h l b = ramp k t h l := by
  rcases lt_or_eq_of_le ht with h'|rfl
  · exact ite_eq_left h'
  · simp [path,ramp_start hk hbl,ramp_end]

theorem back (ht : k ≤ t) (h l b : ℕ) : path k t h l b = ramp k (t-k) l b :=
  ite_eq_right ht.not_gt

theorem path_start (hk : 0 < k) (hlh : l ≤ h) (b : ℕ) : path k 0 h l b = h := by
  rw [path,ite_eq_left hk,ramp_start hk hlh]

theorem path_end (k h l b : ℕ) : path k (2*k) h l b = b := by
  rw [back (by omega : k ≤ 2*k),show 2*k-k = k by omega,ramp_end]

theorem path_drop (hk : 0 < k) (hbl : b ≤ l) (hlh : l ≤ h) (ht : t < 2*k) :
    path k (t+1) h l b ≤ path k t h l b ∧
    path k t h l b ≤ path k (t+1) h l b + h/k + 1 := by
  by_cases hf : t < k
  · rw [front hk hbl hf.le,front hk hbl (by omega : t+1 ≤ k)]
    have hd := ramp_drop hk hf h l
    have : (h-l)/k ≤ h/k := Nat.div_le_div_right (Nat.sub_le h l)
    omega
  · rw [back (by omega : k ≤ t),back (by omega : k ≤ t+1),
      show t+1-k = t-k+1 by omega]
    have hd := ramp_drop hk (by omega : t-k < k) l b
    have : (l-b)/k ≤ h/k := Nat.div_le_div_right ((Nat.sub_le l b).trans hlh)
    omega

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms ramp_drop
#print axioms path_end
#print axioms path_drop
