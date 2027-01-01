import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

/-- A natural CRT representative in one full period. -/
theorem grid {ι : Type} [Fintype ι] {m : ι → ℕ} (pos : ∀ i, 0 < m i)
    (pair : Pairwise fun i j => Nat.Coprime (m i) (m j)) (a : ι → ℕ) :
    ∃ r : ℕ, r < ∏ i, m i ∧ ∀ i, r ≡ a i [MOD m i] := by
  have h : ∀ i ∈ Finset.univ, m i ≠ 0 := fun i _ => (pos i).ne'
  have hp : Set.Pairwise (↑(Finset.univ : Finset ι)) (fun i j => Nat.Coprime (m i) (m j)) :=
    fun _ _ _ _ hne => pair hne
  exact ⟨(Nat.chineseRemainderOfFinset a m Finset.univ h hp).val,
    Nat.chineseRemainderOfFinset_lt_prod a m h hp,
    fun i => (Nat.chineseRemainderOfFinset a m Finset.univ h hp).property i (Finset.mem_univ _)⟩

/-- The digit a can equal the modulus. It is never replaced by a reduced
residue in the equation n = a + q m. -/
theorem quotient {a m M r j : ℕ} (hm : 0 < m) (d : m ∣ M)
    (rlt : r < M) (ha : a ≤ m) (hr : r ≡ a [MOD m]) :
    ∃ q : ℕ, 2*(j+1)*M+r = a+q*m ∧ q ≤ 2*(j+1)*M+r := by
  have ml := Nat.le_of_dvd (show 0 < M by omega) d
  have le : a ≤ 2*(j+1)*M+r := by nlinarith
  have h0 : 2*(j+1)*M ≡ 0 [MOD m] :=
    Nat.modEq_zero_iff_dvd.mpr (d.trans (dvd_mul_left _ _))
  have he : 2*(j+1)*M+r ≡ a [MOD m] := by simpa using h0.add hr
  obtain ⟨q,hq⟩ := he.symm.dvd'
  rw [mul_comm m q] at hq
  exact ⟨q,by omega,by nlinarith only [show q*m ≤ 2*(j+1)*M+r by omega,hm]⟩

end
end Erdos366.Phases
