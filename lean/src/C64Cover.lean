import OAI.NumberTheory.Beal.Profile.Band
import OAI.NumberTheory.Beal.Profile.Covers
import Mathlib.FieldTheory.Finite.GaloisField

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Profile
variable {f : ℝ → ℝ}

theorem envelope (p : Nat.Primes) (hf : Window 0 f) :
    ∃ (m : ℕ) (D : Band) (t : ℝ), 0 < m ∧ 0 ≤ t ∧
      Covers ((p.val:ℝ)^m) D ∧ D.len = Real.log ((p.val:ℝ)^m) ∧
      ∀ r, 0 < r → f r ≤ D.up 0 t r := by
  obtain ⟨l,hl,hs⟩ := hf.lower
  obtain ⟨t,ht⟩ := hf.bdd
  obtain ⟨b,hb⟩ := eventually_atTop.1 hf.far
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max 1 (b/l)) hp
  have hq := (max_lt_iff.mp hm).1
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun hh => by simp [hh] at hq)
  have hlb := (div_lt_iff₀ hl).mp (max_lt_iff.mp hm).2
  let D : Band := ⟨l,(p.val:ℝ)^m*l,hl,lt_mul_of_one_lt_left hl hq⟩
  have ht0 := (hf.le hl).trans (ht l hl)
  refine ⟨m,D,t,hm0,ht0,D.covers hq le_rfl,?_,?_⟩
  · exact congrArg Real.log (mul_div_cancel_right₀ _ hl.ne')
  intro r hr
  by_cases h : r ∈ D
  · rw [D.up_of_mem _ _ h,max_eq_right ht0]
    exact ht r hr
  rw [D.up_of_notMem _ _ h]
  by_cases hrl : r < l
  · exact (hs r hr hrl).le
  · exact (hb r (hlb.le.trans (not_lt.mp fun hh => h ⟨not_lt.mp hrl,hh⟩))).le

end
end Erdos366.Columns
