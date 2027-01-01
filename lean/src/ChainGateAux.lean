import ChainBase

/-! Embed a two-line operator into arbitrary ordered coordinates. -/
namespace Global366.SlotEnergy.Component.Chain
open Matrix TwoLines Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]

def move (o : I → ℕ) (i j : I) : I → ℕ :=
  fun r => if r = i then min (o i) (o j) else if r = j then max (o i) (o j) else o r

def gatePerm (o : I → ℕ) (i j : I) : Equiv.Perm I :=
  if o j < o i then Equiv.swap i j else Equiv.refl _

variable {i j : I}

theorem gate_left (h : i < j) (A : Matrix (Fin 2) (Fin 2) K) (B : Matrix I I K) (r s : I) :
    (gate i j A * B) r s =
    if r = i then A 0 0 * B i s + A 0 1 * B j s
    else if r = j then A 1 0 * B i s + A 1 1 * B j s
    else B r s := by
  rw [Matrix.mul_apply]
  by_cases hr : r = i
  · subst r
    rw [ite_eq_left rfl,← sum_subset (subset_univ ({i,j} : Finset I)) (by
      intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      simp [gate,hk.1,hk.2])]
    simp [gate,h.ne,h.ne']
  by_cases hj : r = j
  · subst r
    rw [ite_eq_right hr,ite_eq_left rfl,← sum_subset (subset_univ ({i,j} : Finset I)) (by
      intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      simp [gate,hk.1,hk.2,h.ne'])]
    simp [gate,h.ne,h.ne']
  simp [gate,hr,hj]

theorem gate_right (h : i < j) (B : Matrix I I K) (A : Matrix (Fin 2) (Fin 2) K) (r s : I) :
    (B * gate i j A) r s =
    if s = i then B r i * A 0 0 + B r j * A 1 0
    else if s = j then B r i * A 0 1 + B r j * A 1 1
    else B r s := by
  rw [Matrix.mul_apply]
  by_cases hs : s = i
  · subst s
    rw [ite_eq_left rfl,← sum_subset (subset_univ ({i,j} : Finset I)) (by
      intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      simp [gate,hk.1,hk.2])]
    simp [gate,h.ne,h.ne']
  by_cases hj : s = j
  · subst s
    rw [ite_eq_right hs,ite_eq_left rfl,← sum_subset (subset_univ ({i,j} : Finset I)) (by
      intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      simp [gate,hk.1,hk.2])]
    simp [gate,h.ne,h.ne']
  rw [sum_eq_single s]
  · simp [gate,hs,hj]
  · intro k _ hk
    by_cases he : k = i
    · simp [gate,he,hs,hj]
    by_cases hf : k = j
    · simp [gate,hf,hs,hj,h.ne']
    simp [gate,he,hf,hk]
  · simp

theorem gate_product (h : i < j) (A B : Matrix (Fin 2) (Fin 2) K) :
    gate i j A * gate i j B = gate i j (A * B) := by
  ext r s
  rw [gate_left h]
  by_cases hr : r = i
  · subst r
    by_cases hs : s = i
    · simp [hs,gate,h.ne',Matrix.mul_apply,Fin.sum_univ_two]
    by_cases hj : s = j
    · simp [hj,gate,h.ne',Matrix.mul_apply,Fin.sum_univ_two]
    simp [gate,h.ne',hs,hj]
  by_cases hj : r = j
  · subst r
    by_cases hs : s = i
    · simp [hs,gate,h.ne',Matrix.mul_apply,Fin.sum_univ_two]
    by_cases hy : s = j
    · simp [hy,gate,h.ne',Matrix.mul_apply,Fin.sum_univ_two]
    simp [gate,h.ne',hs,hy]
  simp [gate,hr,hj]

end
end Global366.SlotEnergy.Component.Chain
#print axioms Global366.SlotEnergy.Component.Chain.gate_left
#print axioms Global366.SlotEnergy.Component.Chain.gate_right
#print axioms Global366.SlotEnergy.Component.Chain.gate_product
