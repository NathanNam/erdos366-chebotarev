import SK280Cost
import SK258End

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open scoped BigOperators
variable {K X J I : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)

/-- Project the uniform assignments first to the input tuple, then to
the page read by the first sensor. Neither projection changes its mean. -/
theorem boundMean281 (q t m n y : ℝ) (D : ℕ) (φ : K →+* ℂ) :
    bound280 P q t m n y D φ =
      (D:ℝ) * (∑ k, 𝔼 x : X, samplePrice280 P k q t m n y φ x) +
      (Fintype.card (Fin 2 × I):ℝ)*(1+Real.log (Nat.card (P.Assign D))) := by
  let := Fintype.ofFinite (P.Assign D)
  let Y := P.Noise → Seed (D:ℝ)
  let : Fintype Y := Fintype.ofFinite _
  let e : P.Assign D ≃ (J → X) × Y := Equiv.refl _
  have hc : (Fintype.card (Fin 2 × I) : ℝ) * (1+Real.log (Nat.card (P.Assign D))) =
      ∑ _k : I, 2 * (1+Real.log (Nat.card (P.Assign D))) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  rw [hc,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  let f := samplePrice280 P k q t m n y φ
  have h : (𝔼 x : P.Assign D, f (x.1 (P.page (0,k) 0))) = 𝔼 x : X, f x := by
    refine (split226 e (fun v => f (v (P.page (0,k) 0)))).trans ?_
    exact split226 (Equiv.piSplitAt (P.page (0,k) 0) (fun _ => X)) f
  exact congrArg (fun a : ℝ => (D:ℝ) * a + 2*(1+Real.log (Nat.card (P.Assign D)))) h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.boundMean281
