import SK198Coker1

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
variable {p : Nat.Primes} {e D : ℕ} {σ : Fin e ≃ Fontaine.Branch p E}

abbrev Row198 (n e : ℕ) := (Fin 8 × Fin (n+1)) × Fin e

def slots198 (σ : Fin e ≃ Fontaine.Branch p E) (n : ℕ) (i : Row198 n e) :
    Erdos366.Layer.Slot p E := ((i.1.1.val : ℤ), σ i.2)

def orders198 (p : Nat.Primes) (u : ℝ) (n e : ℕ) (i : Row198 n e) :=
  Change.profile p u n i.1

def taps198 (p : Nat.Primes) (U : (prism p).A) (n : ℕ) (j : Fin (n+1)) :=
  reduction p U ^ (2*j.val)

variable (I : RealLocal.Input (prism p) E σ D)

def raw198 (n : ℕ) (i : Row198 n e) (j : Fin (n+1)) : 𝓞 E :=
  let A := I.constants.A i.1.1 i.2
  SymStep.powerMatrix n A.a A.b A.c A.d i.1.2 j

def entries198 (n : ℕ) (i : Row198 n e) (j : Fin (n+1)) : (prism p).R E :=
  (prism p).const E (raw198 I n i j)

variable {q : ℚ} {U : (prism p).A} (hU : SymStep.RationalShift (prism p) q U)

def table198 (n : ℕ) : Table (prism p) ((prism p).R E) (Row198 n e) (n+1) :=
  branchTable (I.constants.extRows I.model hU n)

omit [NumberField E] [IsGalois ℚ E] in
theorem naturalSlot198 (a : ℕ) (g : Fontaine.Branch p E) :
    slotEv (prism p) (a:ℤ) g = (prism p).ev a g := by
  simp only [slotEv, signedFrob, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  rfl

theorem ideal198 (i : Row198 n e) (x : (prism p).R E) :
    ((table198 I hU n).pt i).ξ ∣ x ↔ parameter (slots198 σ n) i ∣ x := by
  let T := Change.actual (prism p) E
  change T.eta (i.1.1.val,σ i.2) ∣ x ↔ slotXi (prism p) (i.1.1.val:ℤ) (σ i.2) ∣ x
  have h := slotEv_zero (prism p) (i.1.1.val:ℤ) (σ i.2) x
  rw [naturalSlot198] at h
  exact (T.ker (i.1.1.val,σ i.2) x).symm.trans h

include hU in
omit [NumberField E] [IsGalois ℚ E] in
theorem tapsCut198 (n : ℕ) (j : Fin (n+1)) :
    cutoff p ((prism p).R E) (taps198 p U n j) =
      (algebraMap (prism p).A ((prism p).R E) U)^(2*j.val) := by
  have h := bracket_reduction p _ ((prism p).T.pow_mem hU.1 (2*j.val))
  rw [map_pow] at h
  change algebraMap (prism p).A ((prism p).R E) (bracket p ((reduction p U)^(2*j.val))) = _
  rw [h,map_pow]

theorem scaledRow198 (i : Row198 n e) (j : Fin (n+1)) :
    (table198 I hU n).row i j =
      entries198 I n i j * cutoff p ((prism p).R E) (taps198 p U n j) := by
  let A := I.constants.A i.1.1 i.2
  let Y := (prism p).const E
  let T := algebraMap (prism p).A ((prism p).R E) U
  rw [tapsCut198 hU]
  have he : SymStep.entry n i.1.2.val j.val (Y A.a * T^2) (Y A.b) (Y A.c * T^2) (Y A.d) =
    Y (SymStep.entry n i.1.2.val j.val A.a A.b A.c A.d) * T^(2*j.val) := by
    rw [mul_comm _ (T^2),mul_comm (Y A.c), SymStep.entry_scale_col,
      SymStep.entry_map, pow_mul, mul_comm]
  exact he

theorem eval198 (n : ℕ) :
    (table198 I hU n).eval =
      Erdos366.Layer.corrected (entries198 I n) (LinearEquiv.refl _ _) (taps198 p U n) := by
  apply LinearMap.ext
  intro z
  funext i
  change (∑ j, (table198 I hU n).row i j * z j) =
    ∑ j, entries198 I n i j * (cutoff p ((prism p).R E) (taps198 p U n j) * z j)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [scaledRow198,mul_assoc]

theorem mass198 (he : Even n) (hd : max 2 (3*n) ≤ D) {u : ℝ} (hu : 1 ≤ u)
    (hq : 0 ≤ q) (hU : SymStep.RationalShift (prism p) q U) :
    Erdos366.Layer.mass (slots198 σ n)
      (Erdos366.Layer.corrected (entries198 I n) (LinearEquiv.refl _ _) (taps198 p U n))
      (orders198 p u n e) =
        realVolume I n u q + (table198 I hU n).denCost (orders198 p u n e) := by
  rw [← eval198 I hU n]
  exact tableMass198 (table198 I hU n) (slots198 σ n) (orders198 p u n e)
    rfl (ideal198 I hU) (real_spec I he hd hu hq hU)

end

section

open Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Layer OAI.NumberTheory.Beal.Jets
variable {p : Nat.Primes} {e D : ℕ} {σ : Fin e ≃ Fontaine.Branch p E}
variable (I : RealLocal.Input (prism p) E σ D)

def scalar198 (n : ℕ) (i : Row198 n e) : E :=
  (I.constants.t i.1.1 i.2 : E) ^ n

theorem scalarNe198 (i : Row198 n e) : scalar198 I n i ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (I.constants.spec i.1.1 i.2).pos.ne')

variable (b : Row198 n e → Fin (n+1) → E)

/-- Evaluation against the same polynomial quadruple as the integral lift
identifies the row multiplier, even in residue characteristic dividing it. -/
theorem lift198 (i : Row198 n e) (j : Fin (n+1))
    (hrow : σ i.2 (b i j) = Polynomial.aeval (I.generator i.1.1)
      ((SymStep.powerMatrix n (I.polynomials i.1.1).a (I.polynomials i.1.1).b
        (I.polynomials i.1.1).c (I.polynomials i.1.1).d) i.1.2 j)) :
    scalar198 I n i * b i j = (raw198 I n i j : E) := by
  let τ := σ i.2
  let a := I.constants.A i.1.1 i.2
  let P := I.polynomials i.1.1
  let z := I.generator i.1.1
  let t := I.constants.t i.1.1 i.2
  let φ : Polynomial ℚ →+* ℂ_[p] := (Polynomial.aeval (R := ℚ) z).toRingHom
  let ψ := τ.comp (algebraMap (𝓞 E) E)
  have h := I.constants.spec i.1.1 i.2
  have ha : ψ a.a = (t : ℂ_[p]) * φ P.a := h.a
  have hb : ψ a.b = (t : ℂ_[p]) * φ P.b := h.b
  have hc : ψ a.c = (t : ℂ_[p]) * φ P.c := h.c
  have hd : ψ a.d = (t : ℂ_[p]) * φ P.d := h.d
  apply (σ i.2).injective
  rw [map_mul, scalar198, map_pow, map_natCast, hrow]
  change (t:ℂ_[p])^n * φ (SymStep.entry n i.1.2.val j.val P.a P.b P.c P.d) =
    ψ (SymStep.entry n i.1.2.val j.val a.a a.b a.c a.d)
  rw [SymStep.entry_map, SymStep.entry_map, ha,hb,hc,hd,
    mul_comm _ (φ P.a), mul_comm _ (φ P.b), mul_comm _ (φ P.c), mul_comm _ (φ P.d),
    Change.entry_homogeneous n i.1.2.val j.val (Nat.lt_succ_iff.mp i.1.2.isLt), mul_comm]

def clearing198
    (hrow : ∀ (i : Row198 n e) j, σ i.2 (b i j) = Polynomial.aeval (I.generator i.1.1)
      ((SymStep.powerMatrix n (I.polynomials i.1.1).a (I.polynomials i.1.1).b
        (I.polynomials i.1.1).c (I.polynomials i.1.1).d) i.1.2 j)) :
    Erdos366.Flag.Clearing p b where
  scale := scalar198 I n
  ne := scalarNe198 I
  lift := entries198 I n
  rep i j := ⟨1,raw198 I n i j,by simp,by simpa using lift198 I b i j (hrow i j),
    by simp [entries198]⟩

end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Row198
#print axioms Erdos366.Skeleton.Neutral.slots198
#print axioms Erdos366.Skeleton.Neutral.orders198
#print axioms Erdos366.Skeleton.Neutral.taps198
#print axioms Erdos366.Skeleton.Neutral.raw198
#print axioms Erdos366.Skeleton.Neutral.entries198
#print axioms Erdos366.Skeleton.Neutral.table198
#print axioms Erdos366.Skeleton.Neutral.naturalSlot198
#print axioms Erdos366.Skeleton.Neutral.ideal198
#print axioms Erdos366.Skeleton.Neutral.tapsCut198
#print axioms Erdos366.Skeleton.Neutral.scaledRow198
#print axioms Erdos366.Skeleton.Neutral.eval198
#print axioms Erdos366.Skeleton.Neutral.mass198
#print axioms Erdos366.Skeleton.Neutral.scalar198
#print axioms Erdos366.Skeleton.Neutral.scalarNe198
#print axioms Erdos366.Skeleton.Neutral.lift198
#print axioms Erdos366.Skeleton.Neutral.clearing198
