import SK1158Physical
import SK1158Budget
import SK1158Bill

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


open Erdos366.Noise Finset Real Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
set_option maxHeartbeats 7500000
set_option maxRecDepth 65000

/-- Choose the power grid threshold before the assignment space, fields,
    embeddings, signals, signs and cascade data. Both states use the same
    auxiliary coordinates and the same finite norm allowance. -/
theorem realization1158 {S : Type} [Fintype S] (κ : ℝ) (m : S → ℝ)
    (hm : ∀ s, 0 < m s) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ {F K X A : Type} [Field F] [NumberField F] [Field K]
      [Fintype X] [Nonempty X] [Fintype A] [Nonempty A]
      [Fintype (Var X (fun _ : S => Bool) → Bool)]
      (hb : 0 < b) (hs : b^2 ≤ Nat.card X)
      (P : Finset Nat.Primes) [Nonempty P] (w : P → F)
      (hw : ∀ p : P, IsPrimitiveRoot (w p) (gridSize b p.val - 1))
      (split : S → X ≃ A × letters996 P b)
      (e : K →+* F) (x : S → A → K) (v : S → X → letters996 P b)
      (t : (K →+* ℂ) → S → ℝ) (_ht : ∀ φ s, 0 < t φ s)
      (env : Env X) (tap : View Plane X) (hz : tap.Has 0 id) (top : S → ℝ)
      (hi : ∀ a j, IsIntegral ℤ (e (x a j))) (C₀ : ℝ),
      let α := C₀ + 1/2
      let R := rig1158 P b w split (fun a => e ∘ x a) v env tap hz top hw hi
      let T := cut1158 R b hb hs
      let radius := fun σ => radiusP1158 (X:=X) (rho1158 x t σ) m α b
      let G₀ := fun _ : K →+* ℂ => ∑ s, b * (m s / 2 * (1+1/(b:ℝ)^2))
      T.Arch e radius G₀ id ∧
      (∑ u : InfinitePlace F, (Place.inf u).weight *
        (κ/b * (G₀ (u.embedding.comp e) + log (Nat.card T.gears.idx)/2))) <
        κ * (∑ s, m s / 2) + ε ∧
      ∀ {Λ : Type} {I D : Λ → Type} {N : Λ → ℕ} {n : ℕ}
        [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
        (W : ∀ a, Plan692 (I a) (D a) (N a))
        (φ : K →+* ℂ) (Q : S → Bool → ℝ) (δ M : ℝ)
        (y : Layout1106 D N (Var X (fun _ : S => Bool)) n → ℝ) (f : Mark1106 D n → ℝ),
        (∀ j, y (aux1106 N j) = original1158 Q m α b δ X j) →
        let p := auxPay1158 (ι:=fun _ : S => Bool) m α b X
        let fee := fee1076 (D:=D) (N:=N) (J:=Var X (fun _ : S => Bool)) f
        let l := addFee1158 (D:=D) (N:=N) (n:=n) p
        let s := change1076 W (radius φ) (P:=Mark1106 D n)
        (∀ j, state1075 y (s + (b:ℝ) • l) κ b M (some (aux1106 N j)) =
          PowerPrice.extend X (PowerPrice.wt (PowerPrice.shift Q κ α (rho1158 x t φ)) b)
            (charges m α b δ) j) ∧
        (∀ j, (y + (-δ) • (fee + l)) (aux1106 N j) =
          PowerPrice.extend X (PowerPrice.wt Q b) 0 j) := by
  filter_upwards [eventually_ge_atTop 2,(limit1158 κ m).eventually
    (Iio_mem_nhds (lt_add_of_pos_right _ he))] with b hb₂ hcost
  intro F K X A fF nF fK fX hX fA hA fSign hb hs P iP w hw split e x v t ht env tap hz top hi C₀
    α R T radius G₀
  refine ⟨cutArch1158 R b hb hs e radius G₀ id
    (archMode1158 P b w hw split e x v t hb₂ ht env tap hz top hi m hm C₀), ?_, ?_⟩
  · exact lt_of_eq_of_lt (actualCost1158 R b hb hs κ m) hcost
  intro Λ I D N n iD dD W φ Q δ M y f hy
  exact states1158 W Q (rho1158 x t φ) m α b κ δ M (Nat.cast_pos.mpr hb) y f hy

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.realization1158
