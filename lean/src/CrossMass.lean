import CrossEnd
import FlagSize

/-! Each incoming order is at most four times the degree. The mass
constant may depend on the fixed field and fixed mesh count. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net

theorem offer_cap {e : Event (Aut K)} (hr : e.Ready p cl v) (z : Z)
    (i : Fin (n+1)) : e.offer p cl n z i ≤ 2*(p z).base n := by
  have h := (p z).nonnegative n _ hr.bounded
  unfold Event.offer
  split
  · refine ((p z).inside n _ e.h i).2.trans ?_
    unfold Spec.ceiling
    omega
  · unfold Event.exterior Spec.bottom Spec.ceiling
    split <;> omega

theorem extend_cap (x y c d : K) (A : Net K Z n) {es : List (Event (Aut K))}
    (hr : Runs p cl v es w) (z : Z)
    (h : ∀ s, A.src z s ≤ 2*(p z).base n) :
    ∀ s, (Net.extend p cl x y c d A v es).src z s ≤ 2*(p z).base n := by
  induction es generalizing A v with
  | nil => exact h
  | cons e es ih =>
    rw [Runs] at hr
    rw [Net.extend]
    apply ih _ hr.2
    rintro (s|s)
    · exact h s
    · exact offer_cap hr.1 z s.val

theorem cap (x y c d : K) (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) :
    let A := construct x y c d n J d₀
    ∀ i g u, A.raw i g u ≤ 4*n := by
  intro A i g u
  by_cases hu : 0 < u
  · let z : Samples K := (g,⟨u,hu⟩)
    have ht : (allPieces z).t ≤ 2 := by
      change (Trace.cut 192 u).toNat ≤ 2
      have hh := (Trace.cut_bounds 192 u).2
      omega
    have hb : 2*(allPieces z).base n ≤ 4*n := by
      have hh := Nat.mul_le_mul_left n ht
      unfold Spec.base
      omega
    rw [Net.raw,dite_eq_left hu]
    refine le_trans ?_ hb
    cases i with
    | inl i =>
      change (allPieces z).base n ≤ 2*(allPieces z).base n
      omega
    | inr s =>
      exact extend_cap x y c d (beginNet K (Samples K) n)
        (complete allPieces label d₀ hj he) z (fun s => Empty.elim s) s
  · simp [Net.raw,hu]

def rowConstant (K : Type) [Field K] [NumberField K] (J : ℕ) :=
  4*(Fintype.card (Aut K):ℝ)*J+2

theorem row_count (x y c d : K) (d₀ : Listing (Aut K)) (J : ℕ) (hn : 1 ≤ n) :
    let A := construct x y c d n J d₀
    (Fintype.card (Coord n A.S):ℝ) ≤ rowConstant K J*n := by
  intro A
  have hb : (Fintype.card A.S:ℝ) ≤
      2*(Fintype.card (Aut K):ℝ)*J*((n:ℝ)+1) := by
    exact_mod_cast Ortho.count x y c d d₀ n J
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(Fintype.card (Aut K):ℝ)*J)
  change (Fintype.card (Fin (n+1) ⊕ A.S):ℝ) ≤ _
  rw [Fintype.card_sum,Fintype.card_fin]
  push_cast
  unfold rowConstant
  linarith

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms cap
#print axioms row_count
