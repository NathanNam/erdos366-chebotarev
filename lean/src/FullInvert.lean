import Consecutive

/-!
Invert the change of coordinates used by a flag.  The projective
denominator has valuation at most that of the hexagonal determinant
when the initial point is integral.
-/

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape
set_option autoImplicit false

theorem coords {p : Nat.Primes} {ω z : PadicAlgCl p.val} {g : ℝ}
    (F : Spectral.Flag) (hne : F.pivot (hex.row ω z) ≠ 0) (hg : g ≤ 0)
    (hs : JBound (F.slope (hex.row ω z)) 0 g) :
    ∀ i : Fin 2, JBound (hex.row ω z i / F.pivot (hex.row ω z)) 0 g := by
  intro i
  rw [F.slope_coords hne i, mul_div_cancel_left₀ _ hne]
  have hβ : JBound (F.slope (hex.row ω z) * (F.β i : PadicAlgCl p.val)) 0 g := by
    simpa only [zero_add, min_eq_right hg] using hs.mul (JBound.intCast (F.β i))
  exact ((JBound.intCast (F.α i)).mono le_rfl hg).add hβ

theorem invert {p : Nat.Primes} {ω z : PadicAlgCl p.val} {g t : ℝ}
    (hw : hex.Root ω) (hz : VExact p.val z t) (ht : 0 ≤ t) (hg : g ≤ 0)
    (F : Spectral.Flag) (hne : F.pivot (hex.row ω z) ≠ 0)
    (hs : JBound (F.slope (hex.row ω z)) 0 g) :
    JExact z t (min g (-hex.vd p.val) - hex.vd p.val) := by
  let U := F.pivot (hex.row ω z)
  have hU : VBound p.val U 0 := by
    have h₀ := VExact.one.bound.sub (hz.bound.mono ht)
    have hv : VBound p.val (hex.vel ω * z) 0 := by
      simpa only [zero_add] using hw.jet_vel.val.mul (hz.bound.mono ht)
    have h₁ := hw.padicUnit.bound.add hv
    unfold U
    rw [Spectral.Flag.pivot, row_zero, row_one]
    simpa only [zero_add] using (h₀.mul (JBound.intCast (F.β 1)).val).sub
      (h₁.mul (JBound.intCast (F.β 0)).val)
  obtain ⟨u, hu⟩ := VExact.exists (p := p.val) (x := U) hne
  have hu0 := hu.bound_iff.mp hU
  let D := hex.det ω / U
  have hvD : VExact p.val D (hex.vd p.val - u) := hw.val_det.div hu
  have hP := coords F hne hg hs 0
  have hQ := (coords F hne hg hs 1).mono le_rfl (min_le_left g (-hex.vd p.val))
  have hD : JBound D 0 (min g (-hex.vd p.val)) := by
    have h := hw.jet_vel.mul hP
    rw [zero_add, zero_add, zero_add] at h
    have e : hex.row ω z 1 / U + hex.vel ω * (hex.row ω z 0 / U) = D := by
      rw [row_zero, row_one]
      unfold D Shape.det
      ring
    rw [← e]
    exact hQ.add h
  have hN : JBound (D * z) 0 (min g (-hex.vd p.val)) := by
    have h := hw.jet.bound.mul hP
    rw [zero_add, zero_add, zero_add] at h
    have e : hex.row ω z 1 / U - ω * (hex.row ω z 0 / U) = D * z := by
      rw [row_zero, row_one]
      unfold D Shape.det
      ring
    rw [← e]
    exact hQ.sub h
  have h := (hN.exact (hvD.mul hz)).div (hD.exact hvD)
  rw [mul_div_cancel_left₀ _ hvD.ne, add_sub_cancel_left] at h
  exact h.mono (le_min (by linarith only [ht,hu0]) (by linarith only [hu0]))

end Full366

#print axioms Full366.coords
#print axioms Full366.invert
