import FactorEnd

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape
set_option autoImplicit false

/-- Once the valuation exceeds two, these small integral directions coincide.
Indeed the determinant has magnitude at most 32, whereas any nonzero such
integer divisible by the cube of the prime has magnitude at least 64. -/
theorem aligned {p : Nat.Primes} {ω x M : PadicAlgCl p.val} {b : Bool}
    {G F : Spectral.Flag} {d : ℝ} (hp : 3<p.val) (target : hex.TargetRow ω x b G M)
    (hG : ∀ i : Fin 2, |G.α i| ≤ (4:ℤ)) (hF : ∀ i : Fin 2, |F.α i| ≤ (4:ℤ))
    (hd : 2<d) (h : VBound p.val (F.cross (hex.row ω x)) d) :
    F.cross (hex.row ω x)=0 := by
  let k : ℤ := F.α 0 * G.α 1 - F.α 1 * G.α 0
  have he : F.cross (hex.row ω x) = M * k := by
    rw [Spectral.Flag.cross, row_zero, row_one, target.left, target.right]
    unfold k
    push_cast
    ring
  rw [he] at h ⊢
  have hk : |k| ≤ 32 := by
    unfold k
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul (hF 0) (hG 1) (abs_nonneg _) (by decide))
      (mul_le_mul (hF 1) (hG 0) (abs_nonneg _) (by decide))).trans (by decide)
  by_cases hz : k=0
  · simp [hz]
  have hu : VExact p.val M 0 := by
    have hv := target.content.jet.val
    have hf : hex.vf p.val b = 0 := by
      cases b <;> simp [vf,vd,wild,n,show p.val ≠ 3 by omega]
    rwa [hf] at hv
  have ht := hu.mul (OcticInput.intVal p hz).val
  have ha := hd.trans_le (ht.bound_iff.mp h)
  rw [zero_add] at ha
  have hv : 2 < k.natAbs.factorization p.val := by exact_mod_cast ha
  have hn := Int.natAbs_pos.mpr hz
  have hl := (Nat.pow_le_pow_left (show 4 ≤ p.val by omega) 3).trans
    (Nat.le_of_dvd hn ((p.prop.pow_dvd_iff_le_factorization hn.ne').mpr hv))
  rw [← Int.natCast_natAbs] at hk
  omega

end Full366

#print axioms Full366.aligned
