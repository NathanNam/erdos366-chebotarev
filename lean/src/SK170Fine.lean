import SK148Range

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n) (p : Nat.Primes) (v : PPlace E p.val)

/-- One quotient for the prefix and every positive run. The same range
works for both the original jet height and the reduced height, without
any asymptotic comparison between them. The total modulus is divisible
by the product, even when the two factors are not coprime. -/
theorem priorRange (pr : Finset Nat.Primes) (l C : ℕ) :
    ∃ (m : ℕ) (_ : NeZero m) (_ : modulus pr l ∣ m) (F : JetRange (G := G) d p v m),
      C ≤ F.N ∧ C ≤ F.prec ∧ modulus pr l * v.val.resPrime.val ^ F.prec ∣ m ∧
      ∀ r : LiveRun d, d.mesh.z r.val.2.2.1 * (G:ℝ)^60 ≤
        Erdos366.Rho.top v.val.resPrime F.N F.prec F.root := by
  let q := v.val.resPrime
  have hq : 1 < (q.val : ℝ) := by exact_mod_cast q.property.one_lt
  have hp := Real.log_pos hq
  let H := max (d.mesh.z d.mesh.N * jetHeight d G) (d.mesh.z d.mesh.N * (G:ℝ)^60)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (C:ℝ) (H / Real.log q.val))
  have hC : C < N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN : (C:ℝ) < N)
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (N:ℝ) hq
  let prec := Fintype.card L + N
  let root := prec + (e+1)
  have hbig : (N:ℝ) ≤ (q.val:ℝ)^(root-prec) := by
    simp only [root,Nat.add_sub_cancel_left]
    exact he.le.trans (pow_le_pow_right₀ hq.le (Nat.le_succ _))
  have ht : H ≤ Erdos366.Rho.top q N prec root := by
    rw [Erdos366.Rho.top,min_eq_left hbig]
    exact (div_le_iff₀ hp).mp ((le_max_right _ _).trans hN.le)
  refine ⟨modulus pr l * q.val^prec,
    ⟨(mul_pos (modulusPositive pr l) (pow_pos q.property.pos prec)).ne'⟩,dvd_mul_right _ _,
    ⟨N,prec,root,by omega,by unfold prec; omega,by unfold root; omega,
      (le_max_left _ _).trans ht,dvd_mul_left _ _⟩,
    hC.le,hC.le.trans (Nat.le_add_left _ _),dvd_refl _,?_⟩
  intro r
  exact (mul_le_mul_of_nonneg_right (runRight d r) (by positivity : 0 ≤ (G:ℝ)^60)).trans
    ((le_max_right _ _).trans ht)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priorRange
