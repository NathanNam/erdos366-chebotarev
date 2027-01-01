import FactorOdd

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

def walk (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,b)
  | m+1 => walk (2*a+3*b) (a+2*b) m

theorem last_step (a b m : ℕ) :
    walk a b (m+1) = (2*(walk a b m).1 + 3*(walk a b m).2,
                          (walk a b m).1 + 2*(walk a b m).2) := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih => exact ih _ _

theorem walk_lb (a b m : ℕ) : b ≤ (walk a b m).2 := by
  induction m generalizing a b with
  | zero => exact le_rfl
  | succ m ih =>
    rw [walk]
    exact le_trans (by omega : b ≤ a+2*b) (ih _ _)

theorem pell_all (a b : ℕ) (h : a^2=3*b^2+1) :
    ∃ m, walk 1 0 m = (a,b) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b=0
    · subst b
      have ha : a=1 := by nlinarith
      subst a
      exact ⟨0,rfl⟩
    have ba : b<a := by nlinarith
    have h1 : 3*b ≤ 2*a := by nlinarith
    have h2 : a ≤ 2*b := by nlinarith [show 1≤b by omega]
    let r := 2*a-3*b
    let s := 2*b-a
    have hr : r+3*b=2*a := Nat.sub_add_cancel h1
    have hs : s+a=2*b := Nat.sub_add_cancel h2
    have rr : 2*r+3*s=a := by omega
    have ss : r+2*s=b := by omega
    have hh : r^2=3*s^2+1 := by
      have x : (2*r+3*s)^2 = 3*(r+2*s)^2 + 1 := by rw [rr,ss]; exact h
      nlinarith only [x]
    obtain ⟨m,e⟩ := ih s (by omega) r hh
    exact ⟨m+1,by rw [last_step,e]; exact Prod.ext rr ss⟩

theorem pell_data {u k : ℕ} (h : u^2+u+1=3*k^2) :
    ∃ m, 3*(walk 1 0 m).2=2*u+1 := by
  have z : 3 ∣ 2*u+1 := by
    apply Nat.prime_three.dvd_of_dvd_pow (n:=2)
    have e : (2*u+1)^2+3 = 12*k^2 := by linarith
    omega
  obtain ⟨b,hb⟩ := z
  have c : (2*k)^2=3*b^2+1 := by
    have d : (2*u+1)^2+3 = 12*k^2 := by linarith
    rw [hb] at d
    nlinarith
  obtain ⟨m,e⟩ := pell_all _ _ c
  exact ⟨m,by rw [e]; exact hb.symm⟩

end
end Factor366
#print axioms Factor366.last_step
#print axioms Factor366.walk_lb
#print axioms Factor366.pell_all
#print axioms Factor366.pell_data
