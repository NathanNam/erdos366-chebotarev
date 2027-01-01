import SpliceCorrect

/-! A single nonzero scale per scalar column, with no change of the
symmetric columns. These scales commute with every observer's frame. -/
namespace Global366.SlotEnergy.Component.Splice.Net
open Matrix Chain GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {K : Type} [Field K] [NumberField K] {x y c d : K} {n : ℕ}
  {A : System K n}

def rightMatrix (A : System K n) (t : A.S → K) :=
  Matrix.of fun i j => A.X i j * Sum.elim (fun _ => (1:K)) t j

theorem right_valid (hd : x*d-y*c=1) (h : works x y c d A) (σ : K →+* ℂ)
    (t : A.S → K) (ht : ∀ i, t i ≠ 0) (g : Aut K) (u : ℝ) (hu : 0<u) :
    (∀ k, LinearIndependent K (atLevel (fun i => A.raw i g u) (rightMatrix A t).row k)) ∧
    Adapted (priorities n A.r) (rightMatrix A t).row (fun i => A.raw i g u)
      (monomials A.S n x y c d g).row (finalOrders A.scalars n g u) := by
  obtain ⟨D⟩ := witness h g u hu σ
  let _ : LinearOrder (Coord n A.S) := Guide.rankOrder (priorities n A.r)
  let r : Coord n A.S → K := Sum.elim (fun _ => 1) t
  have hr : ∀ i, r i ≠ 0 := by
    rintro (i|j)
    · exact one_ne_zero
    · exact ht j
  have hc : Matrix.diagonal r * monomials A.S n x y c d g =
      monomials A.S n x y c d g * Matrix.diagonal r := by
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases he : block i = block j
    · have hij : r i = r j := by
        cases i <;> cases j <;> simp_all only [block,r,Sum.elim_inl,Sum.elim_inr,
          reduceCtorEq,Option.some.injEq]
      rw [hij,mul_comm]
    · rw [mono_other g i j he,mul_zero,zero_mul]
  have hx : reading A.X x y c d g * (Matrix.diagonal r * monomials A.S n x y c d g) =
      rightMatrix A t := by
    rw [hc,← Matrix.mul_assoc,recover_packet g hd]
    ext i j
    rw [Matrix.mul_diagonal]
    rfl
  have hf := D.asCert.rescaled_free (H:=monomials A.S n x y c d g)
    (monomial_nonzero A.S n g hd _) r hr
  have ha := D.asCert.rescaled_block (p:=priorities n A.r) (H:=monomials A.S n x y c d g)
    (by
      intro i j hij
      refine (D.lead i j hij).trans ?_
      by_cases he : i=j <;> simp [he])
    (fun i j he => mono_other g i j (ne_of_apply_ne A.r he))
    (monomial_nonzero A.S n g hd _) r hr
  rw [← hx]
  convert And.intro hf ha using 3 <;> congr 6
  all_goals exact Subsingleton.elim _ _

end
end Global366.SlotEnergy.Component.Splice.Net
open Global366.SlotEnergy.Component.Splice.Net
#print axioms right_valid
