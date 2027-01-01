import I25Degree
import I25Upper
import I25Frac
import ACEnd

namespace Erdos366.Prices.Interp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]
variable {a : Arena A B} {p : PriceAt B} {v : AbsoluteValue A ℝ}

variable {P : X → MvPolynomial ν A}

/-- The exact exponents with a nonzero coefficient tensor. -/
def active (P : X → MvPolynomial ν A) : Finset (ν →₀ ℕ) :=
  let := Fintype.ofFinite X
  Finset.univ.biUnion fun x => (P x).support

omit [Finite ν] in
theorem mem_active {d : ν →₀ ℕ} : d ∈ active P ↔ coeff P d ≠ 0 := by
  simp [active,coeff, MvPolynomial.mem_support_iff, Function.ne_iff]

omit [Finite ν] in
theorem active_nonempty (hP : P ≠ 0) : (active P).Nonempty := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hP
  obtain ⟨d,hd⟩ := MvPolynomial.support_nonempty.mpr (show P x ≠ 0 from hx)
  exact ⟨d,mem_active.mpr (Function.ne_iff.mpr ⟨x,MvPolynomial.mem_support_iff.mp hd⟩)⟩

omit [Finite ν] [Finite X] in
theorem power_ne (hP : P ≠ 0) (n : ℕ) : tpow P n ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hP
  refine Function.ne_iff.mpr ⟨fun _ => x,?_⟩
  change (∏ _ : Fin n, P x) ≠ 0
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => hx

def peak (Q : PlanePrice v) (L : Layout Plane X) (P : X → MvPolynomial ν A)
    (hP : P ≠ 0) (w : ν → ℝ) (n : ℕ) : ℝ :=
  (active (tpow P n)).sup' (active_nonempty (power_ne hP n)) fun d =>
    Q.real (L.pow n) (coeff (tpow P n) d) - wt d w

/-- The maximum in Prices 1096, divided by the prescribed power. -/
def approx (Q : PlanePrice v) (L : Layout Plane X) (P : X → MvPolynomial ν A)
    (hP : P ≠ 0) (w : ν → ℝ) (n : ℕ) : ℝ :=
  peak Q L P hP w n / n

omit [Finite X] in
theorem cover_power {D : ℕ} (hD : ∀ x, (P x).totalDegree ≤ D) (n : ℕ) :
    ∃ C : Finset (ν →₀ ℕ), C.card = (n * D + Nat.card ν).choose (Nat.card ν) ∧
      ∀ x, (tpow P n x).support ⊆ C := by
  obtain ⟨C,he,hc⟩ := exponent_box ν (n*D)
  refine ⟨C,he,fun x d hd => hc d ?_⟩
  calc
    _ ≤ (tpow P n x).totalDegree := MvPolynomial.le_totalDegree hd
    _ ≤ ∑ j, (P (x j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _j : Fin n, D := Finset.sum_le_sum fun j _ => hD (x j)
    _ = _ := by simp

end
end Erdos366.Prices.Interp
