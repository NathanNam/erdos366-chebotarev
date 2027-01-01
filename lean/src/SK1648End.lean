import SK1644End
import SK1647End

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

theorem averaged1648 (sys : WindowPrice.System E) (v : FinPlace E)
    (r : Fin (G^2) → Readings E C G) (t : Readings E D G) (pr : Finset Nat.Primes)
    (M : Fin (G^2) → Matrix A C (𝓞 E)) (h : A → ℝ)
    (R : Fin (G^2) → Matrix B C (𝓞 E)) (k : B → ℝ) (H b η ε : ℝ)
    (T : Fin (G^2) → ℕ → ℝ) (V : ℕ → ℝ) (Δ loss : Fin (G^2) → ℝ) (hg : 0 < G)
    (hm : ∀ j l, l ≤ 2*G^40 → |increment (r j) sys pr l (1 : Matrix C C (𝓞 E)) (fun _ => H/2) -
      H/2 * T j l| ≤ ε)
    (hu : ∀ l, l ≤ 2*G^40 → |increment (shiftObs187 t (H/2)) sys pr l (1 : Matrix D D (𝓞 E)) (fun _ => b) - V l| ≤ ε)
    (hc : ∀ j, (prefixMean G fun l => increment (r j) sys pr l (M j) h +
      increment (r j) sys pr l (R j) k - H*T j l) ≤ Δ j + (ε + loss j + ε))
    (hhot : ∀ l : ℕ, 1 ≤ l → l ≤ G^40 → ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ Z : ScaledModel v κ,
      (∑ j, Δ j) - (G:ℝ)^2*η ≤ ∑ j, (charge1646 Z.testPrice (r j) pr l (M j) h +
        charge1646 Z.testPrice (r j) pr l (R j) k -
        2 * charge1646 Z.testPrice (r j) pr l (1 : Matrix C C (𝓞 E)) (fun _ => H/2) -
        2 * (charge1646 Z.testPrice (shiftObs187 t (H/2)) pr l (1 : Matrix D D (𝓞 E)) (fun _ => b) - V l))) :
    -(∑ j, loss j) / (G:ℝ)^2 ≤ η + 6*ε := by
  rw [show η + 6*ε = η + 4*ε + 2*ε by ring]
  refine recover1644 hg (fun j l => increment (r j) sys pr l (M j) h +
    increment (r j) sys pr l (R j) k - H*T j l) Δ loss _ _ ?_ hc
  intro l h₁ h₂
  have hl : l ≤ 2*G^40 := by omega
  exact back1647 sys v r t pr l M h R k H b (V l) η ε (fun j => T j l) Δ
    (fun j => hm j l hl) (hu l hl) (hhot l h₁ h₂)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.averaged1648
