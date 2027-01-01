import FullWindow
import Mathlib.NumberTheory.FLT.Three

namespace Odd366
set_option autoImplicit false

/-- If 3 divides the cyclotomic factor, writing u = 3k+1 identifies
    its quotient by 3 with the difference of two consecutive cubes. -/
theorem shared {u y : ℕ} (hu : 1<u) (he : u^2+u+1=3*y^3) : False := by
  have h3 : u%3=1 := by
    have h := congrArg (· % 3) he
    rw [Nat.add_mod,Nat.add_mod (u^2),Nat.pow_mod,Nat.mul_mod 3] at h
    have hm : u%3<3 := Nat.mod_lt _ (by decide)
    interval_cases (u%3) <;> norm_num at *
  obtain ⟨k,hk⟩ : ∃ k : ℕ, u=3*k+1 := ⟨u/3,by omega⟩
  have hy : y ≠ 0 := by
    rintro rfl
    norm_num at he
  apply fermatLastTheoremThree k y (k+1) (by omega) hy (by omega)
  rw [hk] at he
  linarith only [he]

end Odd366
#print axioms Odd366.shared
