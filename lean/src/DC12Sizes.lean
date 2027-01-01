import DC12Balance

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts
open Erdos366.UniformStep (width)
variable {β E : Type} [Field E] [NumberField E] {G H : ℕ}
open Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.RunFactors
open Erdos366.UniformStep (pad grain log_large Separate)
variable {C L : ℝ} {k e : ℕ}
  {P : Pair β E → Fin (k+1) → List (Entry β E)} {J : List (Pair β E)}
  {R : Circles k → ℝ} {m : Circles k → ℕ}

def top (k : ℕ) (L : ℝ) := ((k:ℝ)+1)*L^8+2

/-- Only numerical properties of the actual symbol periods. -/
def Good (G : ℕ) (L C : ℝ) (e : ℕ) (R : Circles k → ℝ) :=
  C+(e:ℝ)+4 < L^8 ∧ top k L ≤ (G:ℝ)/2 ∧
  (∀ s, L^8-1 ≤ R (some s) ∧ R (some s) ≤ top k L) ∧
  ∀ r : Fin k, |R (some r.succ) - R (some r.castSucc) - L^8| ≤ 3

theorem good_of_grid
    (hl : 1 ≤ L) (lg : exp L = G) (large : C+(e:ℝ)+4 < L^8)
    (box : 2*((k:ℝ)+3)*9^9 ≤ L)
    (band : ∀ i, target k G L i ≤ mesh L*m i ∧ mesh L*m i ≤ target k G L i+1)
    (near : ∀ i, |R i - mesh L*m i| ≤ halo L) : Good G L C e R := by
  have p := zero_le_one.trans hl
  have u : (1:ℝ) ≤ L^8 := one_le_pow₀ hl
  refine ⟨large,?_,?_,successive p band near⟩
  · unfold top
    linarith only [u,box_fits lg p box]
  intro s
  obtain ⟨a,b⟩ := true_period p band near (some s)
  simp only [target] at a b
  have h : (s.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ s.isLt
  have v : 0 ≤ L^8 := by positivity
  unfold top
  constructor
  · linarith only [a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.val) v]
  · linarith only [b,mul_le_mul_of_nonneg_right h v]

theorem positive (good : Good G L C e R) (hc : 0 ≤ C) (s : Fin (k+1)) :
    0 < R (some s) := by
  linarith only [hc,good.1,(good.2.2.1 s).1,Nat.cast_nonneg (α:=ℝ) e]

theorem first (good : Good G L C e R)
    (blank0 : ∀ i, P i 0 = []) (i : Pair β E) :
    C+1 < cumulative P R i 0 := by
  have eq := at_symbol P R i 0
  rw [blank0,Erdos366.CommonCuts.total,List.map_nil,List.sum_nil,sub_zero] at eq
  change cumulative P R i 0 = _ at eq
  rw [eq]
  linarith only [good.1,(good.2.2.1 0).1,Nat.cast_nonneg (α:=ℝ) e]

end
end Erdos366.GroupOrder
