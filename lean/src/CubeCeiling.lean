import CubeScores

namespace CubeTail366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Mixed366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 650

theorem ceiling {n : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hm : n%9=4) : n+1 < 2^432 := by
  by_contra! high
  let B := -(n:ℤ)
  have eb : B.natAbs = n := by simp [B]
  have big : 2^182 ≤ B.natAbs := by rw [eb]; omega
  have a := OcticGlobal.assembled Consecutive366.comparison big
    (by norm_num : (1:ℝ)<3.87) (bill (n+1))
    (fun _ _ _ hx h h' => special_scores hm h h' (by rw [hx]; simp [B]) hf hg)
  rw [eb] at a
  have u := log_le_log (by exact_mod_cast (by omega : 0<n) : (0:ℝ)< n)
    (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ ↑(n+1:ℕ))
  have lo := log_le_log (by positivity : (0:ℝ)<2^432)
    (by exact_mod_cast high : (2:ℝ)^432 ≤ ↑(n+1:ℕ))
  rw [log_pow,Nat.cast_ofNat] at lo
  have c3 : 1.098612 ≤ log 3 := by beal_num
  linarith only [a,u,OcticScore.sharper_cost,lo,log_two_gt_d9,c3]

theorem two_shapes {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hi : 2^910 ≤ Weighted93.weight (n+1)) :
    ∃ x : ℕ, Squarefree x ∧ Nat.Coprime x 6 ∧
      ((n+1=x^3 ∧ (n%9=0 ∨ n%9=7)) ∨ (n+1=5^5*x^3 ∧ n%9=1)) :=
  top_residue hn hf hg hi (CubeTail366.ceiling hf hg)

end
end CubeTail366
#print axioms CubeTail366.ceiling
#print axioms CubeTail366.two_shapes
