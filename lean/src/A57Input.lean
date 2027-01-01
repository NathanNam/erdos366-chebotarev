import A57Coeff

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

variable {ι n R E K : Type} [CommRing R] [Field E] [Field K]
  (s : R →+* E) (f : E →+* K) (z : ι → K) (D : K) (e : n → ι)
  (B : Matrix n n R) (r : n → MvPolynomial ι R)
variable (Z : Matrix n n (MvPolynomial ι R)) (P : MvPolynomial ι R)
  (q : n → MvPolynomial (Option ι) E)

def substVD : MvPolynomial (Option ι) E →+* K :=
  eval₂Hom f (Option.elim' D z)

def inputs (i : n) : K := z (e i) * substVD f z D (q i)

variable {A : Subring K} {l : n → ℝ}

theorem makeZ_mem (h : Basis A f z D e l)
    (hZ : ∀ i j, constantCoeff (Z i j) = 0) (i j : n) :
    substVD f z D (makeZ s Z i j) ∈ A := by
  simp only [substVD,coe_eval₂Hom,makeZ,Matrix.map_apply,eval₂_mul,eval₂_sub,
    eval₂_one,eval₂_X,eval₂_rename,eval₂_map]
  exact gated s f z D e h _ (hZ i j)

theorem multiplier_mem (h : Basis A f z D e l) (hP : constantCoeff P = 0) :
    substVD f z D (MvPolynomial.map s (phi P)) ∈ A := by
  simp only [substVD,coe_eval₂Hom,eval₂_map,phi_eval]
  exact A.add_mem A.one_mem (gated s f z D e h _ hP)

variable [Fintype n]

/-- Affine representation of the actual deformed vector in the
head inputs. Cancellation uses nonzero phases in the field. -/
theorem affine_identity (hn : ∀ j, z j ≠ 0) :
    substVD f z D ∘ makeY s e B q r =
      fun i => inputs f z D e q i +
        (∑ k, adjust s f z D e B i k * inputs f z D e q k) + bias s f z D r i := by
  funext i
  simp only [Function.comp_apply,makeY,substVD,coe_eval₂Hom,eval₂_add,eval₂_mul,
    eval₂_X,eval₂_one,eval₂_sub,eval₂_sum,eval₂_C,eval₂_rename,eval₂_map]
  change z (e i) * (substVD f z D (q i) + (1-D) *
      ∑ k, f (s (B i k)) * substVD f z D (q k)) + bias s f z D r i = _
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  unfold inputs adjust
  field_simp [hn]

end
end Erdos366.Affine
