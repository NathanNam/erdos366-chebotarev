import D57Source

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

variable {ι n R E K : Type} [CommRing R] [Field E] [Field K]
  (s : R →+* E) (f : E →+* K) (z : ι → K) (D : K) (e : n → ι)
  (B : Matrix n n R) (r : n → MvPolynomial ι R)

/-- The head phases are nonzero in the fraction field. -/
structure Basis (A : Subring K) (f : E →+* K) (z : ι → K) (D : K)
    (e : n → ι) (l : n → ℝ) : Prop where
  coeff : ∀ a, f a ∈ A
  nz : ∀ j, z j ≠ 0
  var : ∀ j, z j ∈ A
  pair : ∀ j, D * z j ∈ A
  ratio : ∀ i k, l k < l i → z (e i) / z (e k) ∈ A
  shift : ∀ i k, l k < l i → D * (z (e i) / z (e k)) ∈ A

def adjust : Matrix n n K :=
  fun i k => ((1-D) * (z (e i) / z (e k))) * f (s (B i k))

def bias : n → K := fun i => (1-D) * eval₂ (f.comp s) z (r i)

variable {A : Subring K} {l : n → ℝ}

theorem adjust_mem (h : Basis A f z D e l) (ho : ordered l B) (i k : n) :
    adjust s f z D e B i k ∈ A := by
  by_cases hb : B i k = 0
  · simp [adjust,hb]
  unfold adjust
  rw [sub_mul,one_mul]
  exact A.mul_mem (A.sub_mem (h.ratio i k (ho i k hb)) (h.shift i k (ho i k hb)))
    (h.coeff _)

/-- Every surviving monomial of a polynomial with zero constant term
has at least one variable to pair with D. -/
theorem gated (h : Basis A f z D e l) (P : MvPolynomial ι R)
    (hP : constantCoeff P = 0) : (1-D) * eval₂ (f.comp s) z P ∈ A := by
  classical
  rw [P.as_sum,eval₂_sum,Finset.mul_sum]
  apply A.sum_mem
  intro m hm
  have hn : m ≠ 0 := by
    intro he
    subst m
    exact mem_support_iff.mp hm ((constantCoeff_eq P).symm.trans hP)
  obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp hn
  change m j ≠ 0 at hj
  obtain ⟨u,hu⟩ := exists_add_of_le
    (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))
  rw [add_comm] at hu
  generalize P.coeff m = a
  rw [hu,monomial_add_single,pow_one,eval₂_mul,eval₂_X,mul_left_comm]
  apply A.mul_mem
  · rw [eval₂_monomial]
    exact A.mul_mem (h.coeff _) (A.prod_mem (fun j _ => A.pow_mem (h.var j) _))
  rw [sub_mul,one_mul]
  exact A.sub_mem (h.var j) (h.pair j)

end
end Erdos366.Affine
