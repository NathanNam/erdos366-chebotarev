import I25Glue
import I25Measure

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

variable {Q : PlanePrice v} (r : Lifted Q) {J : Type} (w : J → ℝ)

/-- These two components form a tensor price at the actual weighted
Gauss absolute value on the rational function field. -/
def whole (r : Lifted Q) (w : J → ℝ) : Compatible r w := (assemble r w).some

theorem whole_abs (P : MvPolynomial J A) :
    (whole r w).av (insertPoly P) = gauss v w P := (whole r w).absolute P

theorem whole_fraction (P D : MvPolynomial J A) :
    (whole r w).av (insertPoly P / insertPoly D) = gauss v w P / gauss v w D := by
  rw [map_div₀,whole_abs,whole_abs]

theorem whole_constant (L : Layout Plane X) (T : X → A) :
    (whole r w).price.real L (insertPoly ∘ (MvPolynomial.C ∘ T)) = Q.real L T := by
  let e : Empty ↪ J := ⟨Empty.elim,fun x => nomatch x⟩
  have h := (whole r w).finite e L (MvPolynomial.C ∘ T)
  rw [constant_value] at h
  have hc : MvPolynomial.rename e ∘ (MvPolynomial.C ∘ T) = MvPolynomial.C ∘ T :=
    funext fun x => MvPolynomial.rename_C _ _
  rw [hc] at h
  exact h

theorem whole_constant_val (L : Layout Plane X) (T : X → A) :
    (whole r w).price.val L (insertPoly ∘ (MvPolynomial.C ∘ T)) = Q.val L T := by
  have h : insertPoly ∘ (MvPolynomial.C ∘ T) = (0 : X → RatFunField J A) ↔ T = 0 := by
    have hi := IsFractionRing.injective (MvPolynomial J A) (RatFunField J A)
    simp [funext_iff,insertPoly,map_eq_zero_iff _ hi]
  by_cases hT : T = 0
  · rw [(whole r w).price.val_eq_bot.mpr (h.mpr hT), Q.val_eq_bot.mpr hT]
  rw [(whole r w).price.val_eq_real _ (mt h.mp hT), Q.val_eq_real _ hT,
    whole_constant]

theorem whole_limit (L : Layout Plane X) (P : X → MvPolynomial J A) (hP : P ≠ 0) :
    Tendsto (approx Q L P hP w) atTop
      (𝓝 ((whole r w).price.real L (insertPoly ∘ P))) := by
  obtain ⟨s,T,he⟩ := finite_presentation P
  let f : ↥s ↪ J := ⟨Subtype.val,Subtype.val_injective⟩
  subst P
  have ht : T ≠ 0 := fun hz => hP (funext fun x => by simp [hz])
  change Tendsto (approx Q L (MvPolynomial.rename f ∘ T) hP w) _
    (𝓝 ((whole r w).price.real L (insertPoly ∘ (MvPolynomial.rename f ∘ T))))
  rw [(whole r w).finite]
  exact (converges r (w ∘ f) L T ht).congr fun n => (approx_rename Q L T ht f w n hP).symm

theorem whole_estimate (f : ν ↪ J) {L : Layout Plane X} {s : Finset Plane}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) {P : X → MvPolynomial ν A}
    (hP : P ≠ 0) {D : ℕ} (hD : ∀ x, (P x).totalDegree ≤ D) {n : ℕ} (hn : 0 < n) :
    |(whole r w).price.real L (insertPoly ∘ (MvPolynomial.rename f ∘ P)) -
      approx Q L P hP (w ∘ f) n| ≤
        circleWidth s / n * Real.log (Nat.choose (n * D + Nat.card ν) (Nat.card ν)) := by
  rw [(whole r w).finite]
  exact estimate r (w ∘ f) hs hL hP hD hn

end
end Erdos366.Prices.Interp
