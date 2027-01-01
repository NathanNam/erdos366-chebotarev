import B57Base

namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial Matrix Erdos366.Chain

variable {ι n R S : Type} [CommRing R] [CommRing S] (s : R →+* S)

section Vector
variable [Fintype n] (e : n → ι) (B : Matrix n n R)
  (q : n → MvPolynomial (Option ι) S) (r : n → MvPolynomial ι R)

/-- Spectral 4450–4472. The lower entries may be placed directly in B,
with the forbidden entries set to zero. The identities hold for any B.
The extra variable indexed by none represents D. -/
def makeY (i : n) : MvPolynomial (Option ι) S :=
  X (some (e i)) * (q i + (1 - X none) * ∑ k, C (s (B i k)) * q k) +
    (1 - X none) * rename some (MvPolynomial.map s (r i))

theorem makeY_eval [DecidableEq n] (f : S →+* ℂ) (z : ι → ℂ) (D : ℂ) :
    eval₂ f (Option.elim' D z) ∘ makeY s e B q r =
      valueY (z ∘ e) (B.map (f.comp s)) (eval₂ f (Option.elim' D z) ∘ q)
        (eval₂ (f.comp s) z ∘ r) D := by
  funext i
  simp only [Function.comp_apply,makeY,valueY,Pi.add_apply,Pi.smul_apply,
    mulVec_diagonal,smul_eq_mul]
  simp only [mulVec,dotProduct,Matrix.map_apply,eval₂_add,
    eval₂_mul,eval₂_sub,eval₂_one,eval₂_X,eval₂_sum,eval₂_C,eval₂_rename,eval₂_map]
  rfl

theorem makeY_one (i : n) :
    atOne (makeY s e B q r i) = X (e i) * atOne (q i) := by
  simp only [makeY,map_add,map_mul,map_sub,map_one,atOne_none,atOne_some,
    sub_self,zero_mul,add_zero]

end Vector

variable (Z : Matrix n n (MvPolynomial ι R))

/-- The same scalar deformation is used at every matrix entry. -/
def makeZ : Matrix n n (MvPolynomial (Option ι) S) :=
  Z.map fun p => (1 - X none) * rename some (MvPolynomial.map s p)

theorem makeZ_symm (hz : Z.IsSymm) : (makeZ s Z).IsSymm :=
  hz.map (fun p => (1 - X none) * rename some (MvPolynomial.map s p))

theorem makeZ_eval (f : S →+* ℂ) (z : ι → ℂ) (D : ℂ) :
    (makeZ s Z).map (eval₂ f (Option.elim' D z)) =
      valueZ (Z.map (eval₂ (f.comp s) z)) D := by
  ext i j
  simp only [makeZ,valueZ,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    eval₂_mul,eval₂_sub,eval₂_one,eval₂_X,eval₂_rename,eval₂_map]
  rfl

theorem makeZ_one (i j : n) : atOne (makeZ s Z i j) = 0 := by
  simp only [makeZ,Matrix.map_apply,map_mul,map_sub,map_one,atOne_none,sub_self,zero_mul]

end
end Erdos366.Head
