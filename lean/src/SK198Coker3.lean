import SK198Coker2

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


section

open Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Layer OAI.NumberTheory.Beal.Jets

theorem unitDen198 (p : Nat.Primes) (r t n : ℕ) (ht : 0 < t)
    (m q : ℝ) (z : ℂ_[p]) (hz : VExact p.val z ((p.val:ℝ)^r * (q/2))) :
    1 / (p.val:ℝ)^r * m * SymStep.ord p (((t:ℂ_[p]) * z)^n) * Real.log p.val =
      m * ((p.val:ℝ)^(-(r:ℤ)) * (-Real.log ‖(t:ℂ_[p])^n‖)) +
        m * n * (q/2) * Real.log p.val := by
  have ht' : (t:ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have e := ((VExact.of_log (p := p.val) ht').mul hz).pow n
  rw [SymStep.ord, e.log_eq, zpow_neg, zpow_natCast, norm_pow, Real.log_pow]
  have hpos : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hlog : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
  field_simp

variable {p : Nat.Primes} {e D : ℕ} {σ : Fin e ≃ Fontaine.Branch p E}
variable (I : RealLocal.Input (prism p) E σ D)
variable {q : ℚ} {U : (prism p).A} (hU : SymStep.RationalShift (prism p) q U)

include hU in
theorem tapsNe198 (n : ℕ) (j : Fin (n+1)) : taps198 p U n j ≠ 0 := by
  apply pow_ne_zero
  intro h
  have h0 := bracket_reduction p U hU.1
  rw [h,bracket_zero] at h0
  exact (hU.2 0).ne (by rw [← h0,map_zero])

theorem branchDen198 (i : Row198 n e) :
    ((table198 I hU n).pt i).θ ((table198 I hU n).den i) =
      ((I.constants.t i.1.1 i.2 : ℂ_[p]) * (prism p).atShift i.1.1.val U)^n := by
  let H := Change.numberFrame (prism p) E σ
  change (H.branch i.1.1.val i.2).θ
    (((I.constants.t i.1.1 i.2 : (Change.actual (prism p) E).R) * H.up U)^n) = _
  rw [map_pow, map_mul, map_natCast, H.restrict]

theorem den198 (k : Row198 n e → ℕ) :
    (table198 I hU n).denCost k * Real.log p.val =
      (∑ i, Erdos366.Flag.charge (slots198 σ n) k i (scalar198 I n i)) +
        (∑ i, (k i : ℝ) * (n:ℝ) * ((q:ℝ)/2)) * Real.log p.val := by
  rw [Table.denCost,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [branchDen198, Erdos366.Flag.charge, scalar198, map_pow, map_natCast]
  exact unitDen198 p i.1.1.val (I.constants.t i.1.1 i.2) n
    (I.constants.spec i.1.1 i.2).pos (k i) q _ (hU.2 i.1.1.val)

/-- The signed cost on positive representatives is the actual symmetric
table volume in natural units plus the known cost of the shift on the
clearing denominators. All integer clearing factors cancel. -/
theorem signed198 (he : Even n) (hd : max 2 (3*n) ≤ D) {u : ℝ} (hu : 1 ≤ u)
    (hq : 0 ≤ q) (hU : SymStep.RationalShift (prism p) q U)
    (b : Row198 n e → Fin (n+1) → E) (hb : Erdos366.Layer.Independent (slots198 σ n) b)
    (hrow : ∀ (i : Row198 n e) j, σ i.2 (b i j) = Polynomial.aeval (I.generator i.1.1)
      ((SymStep.powerMatrix n (I.polynomials i.1.1).a (I.polynomials i.1.1).b
        (I.polynomials i.1.1).c (I.polynomials i.1.1).d) i.1.2 j)) :
    Erdos366.Flag.signedCost (slots198 σ n) (orders198 p u n e) (LinearEquiv.refl _ _)
      b (fun j => nu p (taps198 p U n j)) =
      (realVolume I n u q +
        ∑ i, (orders198 p u n e i : ℝ) * (n:ℝ) * ((q:ℝ)/2)) * Real.log p.val := by
  rw [(Erdos366.Flag.signed_laws _ _ _ b hb).1 (taps198 p U n) (tapsNe198 hU n),
    Erdos366.Flag.clear_rows _ _ _ _ (tapsNe198 hU n) b hb (clearing198 I b hrow)]
  change colength (slots198 σ n) (Erdos366.Layer.corrected (entries198 I n) (LinearEquiv.refl _ _)
    (taps198 p U n)) (orders198 p u n e) -
      (∑ i, Erdos366.Flag.charge (slots198 σ n) (orders198 p u n e) i
        (scalar198 I n i)) = _
  rw [colength, mass198 I he hd hu hq hU,add_mul,den198]
  ring

end

section

open Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Layer OAI.NumberTheory.Beal.Jets Erdos366.Flag

variable {p : Nat.Primes} {e D : ℕ} {σ : Fin e ≃ Fontaine.Branch p E}

theorem tapUnits198 {q : ℚ} {U : (prism p).A}
    (hU : SymStep.RationalShift (prism p) q U) (n : ℕ) (j : Fin (n+1)) :
    nu p (taps198 p U n j) = (q:ℝ) * Real.log p.val * j.val := by
  have h := (hU.2 0).pow (2*j.val)
  rw [Fontaine.atShift_apply, (prism p).frob_teich 0 hU.1, pow_zero, pow_one] at h
  have e := bracket_reduction p _ ((prism p).T.pow_mem hU.1 (2*j.val))
  rw [map_pow] at e
  rw [nu_eq, val0_bracket, taps198, e, map_pow, SymStep.ord, h.log_eq]
  push_cast
  ring

theorem extendPositive198 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hr : ∀ r : ℚ, 0 ≤ r → f r = g r) {q : ℝ} (hq : 0 ≤ q) : f q = g q := by
  have h : ∀ a : ℝ, f |a| = g |a| := by
    refine fun a => (Rat.denseRange_cast (𝕜 := ℝ)).induction_on
      (p := fun x => f |x| = g |x|) a ?_ ?_
    · exact isClosed_eq (hf.comp continuous_abs) (hg.comp continuous_abs)
    · intro r
      simpa only [Rat.cast_abs] using hr |r| (abs_nonneg _)
  simpa only [abs_of_nonneg hq] using h q

/-- Centering the taps exactly cancels the uniform translation from the
denominator of each branch. Density and continuity then remove the
rationality condition, including the endpoint of zero shift. -/
theorem centered198 (I : RealLocal.Input (prism p) E σ D)
    (he : Even n) (hd : max 2 (3*n) ≤ D) {u : ℝ} (hu : 1 ≤ u)
    {q : ℝ} (hq : 0 ≤ q) (b : Row198 n e → Fin (n+1) → E)
    (hb : Erdos366.Layer.Independent (slots198 σ n) b)
    (hrow : ∀ (i : Row198 n e) j, σ i.2 (b i j) = Polynomial.aeval (I.generator i.1.1)
      ((SymStep.powerMatrix n (I.polynomials i.1.1).a (I.polynomials i.1.1).b
        (I.polynomials i.1.1).c (I.polynomials i.1.1).d) i.1.2 j)) :
    signedCost (slots198 σ n) (orders198 p u n e) (LinearEquiv.refl _ _) b
      (fun j => q * Real.log p.val * ((j.val:ℝ) - (n:ℝ)/2)) =
      realVolume I n u q * Real.log p.val := by
  let L := Real.log p.val
  let f := signedCost (slots198 σ n) (orders198 p u n e) (LinearEquiv.refl _ _) b
  let w (r : ℝ) (j : Fin (n+1)) := r * L * ((j.val:ℝ) - (n:ℝ)/2)
  have law := (signed_laws (slots198 σ n) (orders198 p u n e)
    (LinearEquiv.refl _ _) b hb).2.2.2
  have hw : Continuous w := continuous_pi fun j =>
    (continuous_id.mul continuous_const).mul continuous_const
  refine extendPositive198 (f := fun r => f (w r)) (g := fun r => realVolume I n u r * L)
    (law.1.comp hw) ((real_continuous I he hd hu).mul continuous_const) ?_ hq
  intro r hr
  obtain ⟨U,hU⟩ := SymStep.shift_exists (prism p) r hr
  have hw' : w r = fun j => nu p (taps198 p U n j) + (-(r:ℝ)*L*((n:ℝ)/2)) := by
    funext j
    rw [tapUnits198 hU]
    unfold w L
    ring
  change f (w r) = _
  unfold f
  rw [hw',law.2,signed198 I he hd hu hr hU b hb hrow]
  unfold L orderSum
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unitDen198
#print axioms Erdos366.Skeleton.Neutral.tapsNe198
#print axioms Erdos366.Skeleton.Neutral.branchDen198
#print axioms Erdos366.Skeleton.Neutral.den198
#print axioms Erdos366.Skeleton.Neutral.signed198
#print axioms Erdos366.Skeleton.Neutral.tapUnits198
#print axioms Erdos366.Skeleton.Neutral.extendPositive198
#print axioms Erdos366.Skeleton.Neutral.centered198
