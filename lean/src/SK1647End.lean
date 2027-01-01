import SK1646End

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


open WindowPrice
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 900000
set_option maxRecDepth 12700
variable {C D A B : Type} [Fintype C] [Fintype D] [Fintype A] [Fintype B]

theorem chargeLoss1647 (F R m u T V H ε : ℝ)
    (hm : |m - H/2 * T| ≤ ε) (hu : |u - V| ≤ ε) :
    F + R - 2*m - 2*(u - V) - 4*ε ≤ F + R - H*T := by
  linarith only [(abs_le.mp hm).1,(abs_le.mp hu).1]

theorem back1647 (sys : WindowPrice.System E) (v : FinPlace E)
    (r : Fin (G^2) → Readings E C G) (t : Readings E D G) (pr : Finset Nat.Primes) (l : ℕ)
    (M : Fin (G^2) → Matrix A C (𝓞 E)) (h : A → ℝ)
    (R : Fin (G^2) → Matrix B C (𝓞 E)) (k : B → ℝ) (H b V η ε : ℝ)
    (T Δ : Fin (G^2) → ℝ)
    (hm : ∀ j, |increment (r j) sys pr l (1 : Matrix C C (𝓞 E)) (fun _ => H/2) -
      H/2 * T j| ≤ ε)
    (hu : |increment (shiftObs187 t (H/2)) sys pr l (1 : Matrix D D (𝓞 E)) (fun _ => b) - V| ≤ ε)
    (hhot : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ Z : ScaledModel v κ,
      (∑ j, Δ j) - (G:ℝ)^2*η ≤ ∑ j, (charge1646 Z.testPrice (r j) pr l (M j) h +
        charge1646 Z.testPrice (r j) pr l (R j) k -
        2 * charge1646 Z.testPrice (r j) pr l (1 : Matrix C C (𝓞 E)) (fun _ => H/2) -
        2 * (charge1646 Z.testPrice (shiftObs187 t (H/2)) pr l (1 : Matrix D D (𝓞 E)) (fun _ => b) - V))) :
    (∑ j, Δ j) - (G:ℝ)^2*(η + 4*ε) ≤
      ∑ j, (increment (r j) sys pr l (M j) h + increment (r j) sys pr l (R j) k - H*T j) := by
  have h₀ := four1646 sys v r t pr l M h R k H b V _ hhot
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
    chargeLoss1647 (increment (r j) sys pr l (M j) h)
      (increment (r j) sys pr l (R j) k) _ _ (T j) V H ε (hm j) hu
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow] at h₁
  refine le_trans ?_ h₁
  rw [mul_add,sub_add_eq_sub_sub]
  exact sub_le_sub h₀ le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chargeLoss1647
#print axioms Erdos366.Skeleton.Neutral.back1647
