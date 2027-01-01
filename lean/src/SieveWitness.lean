import Consecutive

/-!
At a tame prime, the nearest target lemma gives the required valuation.
The full jet estimate need not lose one when the input jet has equal
valuation and derivative bounds. Recover that precision before changing
coordinates and applying the spectral flag estimate.
-/

namespace Sieve366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Spectral
set_option autoImplicit false

section Tame

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {m : ℝ} {n : ℕ}

/-- At a tame root the linear coefficient of the power map is a unit. -/
private theorem peel_one (hx : JBound (x^n - 1) m m)
    (hn : VExact p (n : PadicAlgCl p) 0)
    (hnear : VBound p (x-1) m) (hm : 0 < m) : JBound (x-1) m m := by
  have hunit : VExact p x 0 := by
    simpa using VExact.one.add_of_lt hnear hm
  refine ⟨hnear, fun j => ?_⟩
  have hproxy := (j.proxy hnear).pow_sub_one hm.le n
  have hcoeff := hn.coe.mul (hunit.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast, mul_zero, add_zero] at hcoeff
  apply hcoeff.cancel_left
  rw [zero_add]
  exact (hproxy.der_iff le_rfl).mp (hx.der j)

/-- Preserve the full derivative bound on the branch selected by proximity. -/
private theorem peel (hx : JBound (x^n - y^n) m m) (hy : JExact y 0 0)
    (hn : VExact p (n : PadicAlgCl p) 0)
    (hnear : VBound p (x-y) m) (hm : 0 < m) : JBound (x-y) m m := by
  have hne := hy.val.ne
  have hy' : JExact y 0 (0-0) := by simpa using hy
  have hz := hx.div (hy'.pow_loss n)
  rw [sub_div, div_self (pow_ne_zero n hne), ← div_pow] at hz
  simp only [mul_zero, sub_zero, add_zero, neg_zero, zero_add, min_self] at hz
  have hnear' := hnear.div hy.val
  rw [sub_div, div_self hne, sub_zero] at hnear'
  have h := (peel_one hz hn hnear' hm).mul hy.bound
  simpa only [sub_mul, div_mul_cancel₀ _ hne, one_mul, add_zero, zero_add, min_self] using h

variable {w z : PadicAlgCl p}

private theorem pivot_bound (hw : hex.Root w) (hd : hex.vd p = 0)
    (hz : JBound z 0 0) (F : Flag) : JBound (F.pivot (hex.row w z)) 0 0 := by
  have hw' := hw.jet.bound
  have hv := hw.jet_vel
  rw [hd, neg_zero] at hw' hv
  have hvz : JBound (hex.vel w * z) 0 0 := by simpa using hv.mul hz
  rw [Flag.pivot, row_zero, row_one]
  have h₁ := (JExact.one.bound.sub hz).mul (JBound.intCast (F.β 1))
  have h₂ := (hw'.add hvz).mul (JBound.intCast (F.β 0))
  simpa using h₁.sub h₂

end Tame

/-- The hexagonal flag at 5 admits equal jet prices 5 and 5. -/
theorem mark {p : Nat.Primes} {q g : ℝ} {b : Bool} {w z : PadicAlgCl p.val}
    (hp : p.val = 5) (hq : 1 < q) (hw : hex.Root w) (hne : z^hex.n ≠ ε b)
    (hz : JBound (z^hex.n - ε b) 5 5) (hg : g ≤ score q (hex.weightLog b) 5 5) :
    hex.Witness hq w z g := by
  have wild0 : hex.wild p.val = 0 := by simp [wild, n, hp]
  have vd0 : hex.vd p.val = 0 := by simp [vd, wild0]
  have vf0 : hex.vf p.val b = 0 := by cases b <;> simp [vf, vd0]
  have hval := hex.val_n p.val
  rw [wild0] at hval
  have hm : (0 : ℝ) < 5 := by norm_num
  obtain ⟨x, F, M, h, hx⟩ := exists_near_target hw
    (hz.mono le_rfl (show (5 : ℝ) - 1 ≤ 5 by norm_num)) (by rw [wild0]; exact hm)
  have herr := h.pivot_err hw hx
  rw [wild0, sub_zero] at hx herr
  have ht : JExact (x^hex.n) 0 (0-0) := by
    rw [h.pow, sub_self]
    exact exact_eps p.val b
  have hx' : JExact x 0 0 := by simpa using ht.of_pow hval
  have hdiff : JBound (z-x) 5 5 := by
    apply peel _ hx' hval hx.val hm
    rw [h.pow]
    exact hz
  have hu : JExact z 0 0 := by
    simpa using hx'.add_of_lt hdiff hm
  have hM := h.content.jet.val
  rw [vf0] at hM
  have hpiv := hM.add_of_lt herr.val hm
  rw [add_sub_cancel] at hpiv
  have hM' : JExact M 0 0 := by
    have he : F.pivot (hex.row w x) = M := by
      rw [Flag.pivot, row_zero, row_one]
      linear_combination (F.β 1 : PadicAlgCl p.val)*h.left -
        (F.β 0 : PadicAlgCl p.val)*h.right + M * F.det_cast (R := PadicAlgCl p.val)
    have h₁ := pivot_bound hw vd0 hx'.bound F
    rw [he] at h₁
    exact h₁.exact hM
  have hd : JBound (hex.det w) 0 0 := by
    simpa only [Shape.det, vd0, neg_zero] using hw.jet.bound.add hw.jet_vel
  have hd' := hM'.mul ((pivot_bound hw vd0 hu.bound F).exact hpiv)
  have hs : JBound (F.slope (hex.row w z)) 5 5 := by
    rw [Flag.slope, ← mul_div_mul_left _ _ hM.ne, h.cross_eq]
    simpa using (hd.mul hdiff).div hd'
  have hcorr : hex.corr w z = 0 * Real.log p.val := by
    have hc := (hs.val.mono hm.le).mul hpiv.bound
    rw [Flag.slope, div_mul_cancel₀ _ hpiv.ne, zero_add] at hc
    simpa using corr_eq hu.val hpiv hc
  have hcross : F.cross (hex.row w z) ≠ 0 := by
    intro he
    have he' := h.cross_eq z
    rw [he, mul_zero] at he'
    exact (mul_ne_zero hw.val_det.ne (sub_ne_zero.mpr (by rintro rfl; exact hne h.pow))) he'.symm
  refine Witness.mark hq hcorr (hex.vd_nonneg p.val) F hpiv.ne hcross
    (h.penalty.ge.trans' (hex.weightLog_nonneg b)) hm.le le_rfl hs ?_ b ?_
  · simpa only [h.penalty, mul_zero, zero_add] using hg
  · simpa using VExact.one.norm_lt hz.val hm

end Sieve366

#print axioms Sieve366.mark
