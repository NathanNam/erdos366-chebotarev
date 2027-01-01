import H57Lift
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MvPolynomial

variable {n σ R : Type} [CommRing R]

/-- Degree in the σ variables of the coefficients of a polynomial in
the auxiliary n variables. -/
def degInputs (p : MvPolynomial n (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∀ k, (p.coeff k).totalDegree ≤ d

variable {p q : MvPolynomial n (MvPolynomial σ R)} {d e : ℕ}

theorem degInputs_X (i : n) : degInputs (X i : MvPolynomial n (MvPolynomial σ R)) 0 := by
  classical
  intro k
  rw [coeff_X]
  split <;> simp

theorem degInputs_C {r : MvPolynomial σ R} (h : r.totalDegree ≤ d) :
    degInputs (C r : MvPolynomial n (MvPolynomial σ R)) d := by
  classical
  intro k
  rw [coeff_C]
  split
  · exact h
  simp

theorem degInputs_prod (hp : degInputs p d) (hq : degInputs q e) :
    degInputs (p * q) (d + e) := by
  classical
  intro k
  rw [coeff_mul]
  apply (totalDegree_finsetSum _ _).trans
  exact Finset.sup_le (fun j _ => (totalDegree_mul _ _).trans
    (Nat.add_le_add (hp j.1) (hq j.2)))

theorem degInputs_sum {ι : Type} {s : Finset ι}
    {f : ι → MvPolynomial n (MvPolynomial σ R)} (h : ∀ i ∈ s, degInputs (f i) d) :
    degInputs (∑ i ∈ s, f i) d := by
  intro k
  rw [coeff_sum]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le (fun i hi => h i hi k))

theorem degInputs_pow (hp : degInputs p 1) (j : ℕ) : degInputs (p ^ j) j := by
  induction j with
  | zero =>
    rw [pow_zero, ← map_one (C : MvPolynomial σ R →+* MvPolynomial n (MvPolynomial σ R))]
    exact degInputs_C totalDegree_one.le
  | succ j ih =>
    rw [pow_succ]
    exact degInputs_prod ih hp

theorem degInputs_sub (hp : degInputs p d) (hq : degInputs q d) :
    degInputs (p - q) d := by
  have h : degInputs (C (C (-1 : R)) * q) d := by
    simpa only [zero_add] using degInputs_prod (degInputs_C (totalDegree_C (-1 : R)).le) hq
  have he : (C (C (-1 : R)) : MvPolynomial n (MvPolynomial σ R)) = -1 := by simp
  have hm : C (C (-1 : R)) * q = -q :=
    (congrArg (fun t => t * q) he).trans (neg_one_mul q)
  rw [hm] at h
  rw [sub_eq_add_neg]
  intro k
  rw [show (p + -q).coeff k = p.coeff k + (-q).coeff k from
    map_add (MvPolynomial.coeffAddMonoidHom k) p (-q)]
  exact (totalDegree_add _ _).trans (max_le (hp k) (h k))

variable [Algebra ℚ R]

theorem degInputs_rat (r : ℚ) :
    degInputs (C (algebraMap ℚ (MvPolynomial σ R) r) : MvPolynomial n (MvPolynomial σ R)) 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact degInputs_C (totalDegree_C _).le

theorem degInputs_trunc (hp : degInputs p 1) (m : ℕ) :
    degInputs (truncR p (m+1)) m := by
  unfold truncR
  apply degInputs_sum
  intro j hj k
  have h := degInputs_prod (degInputs_rat ((j.factorial : ℚ)⁻¹)) (degInputs_pow hp j)
  exact (h k).trans (by rw [Nat.zero_add]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj))

variable [Fintype n] (b : ℕ) (y : n → MvPolynomial σ R) (Z : Matrix n n (MvPolynomial σ R))
  (hy : ∀ i, (y i).totalDegree ≤ 1) (hz : ∀ i j, (Z i j).totalDegree ≤ 0)
include hy hz

theorem degInputs_generator : degInputs (generatorR b y Z) 1 := by
  apply degInputs_sub
  · unfold linearR
    apply degInputs_sum
    intro i _
    exact degInputs_prod (degInputs_X i) (degInputs_C (hy i))
  have hq : degInputs (∑ i, X i * ∑ j, C (Z i j) * X j) 0 := by
    apply degInputs_sum
    intro i _
    refine degInputs_prod (e := 0) (degInputs_X i) ?_
    apply degInputs_sum
    intro j _
    exact degInputs_prod (degInputs_C (hz i j)) (degInputs_X j)
  intro k
  exact (degInputs_prod (degInputs_rat _) hq k).trans (by norm_num)

/-- Spectral 4485–4489. The coefficient index controls the degree in
the affine inputs. The matrix Z can have any entries constant in them. -/
theorem hermiteR_degree (k : n →₀ ℕ) :
    (hermiteR b y Z k).totalDegree ≤ ∑ i, k i := by
  unfold hermiteR
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_natCast (C : R →+* MvPolynomial σ R),totalDegree_C,Nat.zero_add]
  exact degInputs_trunc (degInputs_generator b y Z hy hz) _ k

end
end Erdos366.Hermite
