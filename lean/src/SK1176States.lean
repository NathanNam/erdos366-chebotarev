import SK1176Active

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


open Finset Real Gauss PowerPrice
open scoped BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 44000
variable {A : Type} {I D : A → Type} {N : A → ℕ}
    [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (W : ∀ a, Plan692 (I a) (D a) (N a))
    {X S : Type} {ι : S → Type} (Q ρ : ∀ s, ι s → ℝ)
    (m : S → ℝ) (α b κ δ M : ℝ)


def shifted1176 (active : S → Prop) (s : S) (i : ι s) :=
  Q s i + κ * (if active s then α + ρ s i else ρ s i)

theorem states1176 (active : S → Prop) (hb : 0 < b)
    (y : Layout1106 D N (Var X ι) n → ℝ) (f : Mark1106 D n → ℝ)
    (hy : ∀ j, y (aux1106 N j) = weights1172 Q active m α b δ X j) :
    let e := addFee1158 (D:=D) (N:=N) (n:=n) (auxPay1173 (ι:=ι) active m α b X)
    let s := change1076 W (mixedRadius1176 (X:=X) active ρ m α b) (P:=Mark1106 D n)
    let fee := fee1076 (D:=D) (N:=N) (J:=Var X ι) f
    (∀ j, state1075 y (s + b • e) κ b M (some (aux1106 N j)) =
      weights1172 (shifted1176 Q ρ α κ active) active m α b δ X j) ∧
    (∀ j, (y + (-δ) • (fee + e)) (aux1106 N j) =
      PowerPrice.extend X (PowerPrice.wt Q b) 0 j) := by
  intro e s fee
  constructor
  · intro j
    change y (aux1106 N j) + (κ/b) * (mixedRadius1176 active ρ m α b j +
      b * auxPay1173 (ι:=ι) active m α b X j) = _
    rw [hy]
    rcases j with j|⟨s,k⟩
    · simp only [weights1172,auxPay1173,PowerPrice.extend,PowerPrice.wt,shifted1176,
        mixedRadius1176,Sum.elim_inl,Pi.zero_apply]
      field_simp
      ring
    by_cases ha : active s <;>
      simp [weights1172,auxPay1173,PowerPrice.extend,mixedRadius1176,masked1172,ha,charges]
  · intro j
    change y (aux1106 N j) + -δ * (0 + auxPay1173 (ι:=ι) active m α b X j) = _
    rw [hy]
    rcases j with j|⟨s,k⟩
    · simp [weights1172,auxPay1173,PowerPrice.extend]
    by_cases ha : active s <;> simp [weights1172,auxPay1173,PowerPrice.extend,masked1172,ha,charges]



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shifted1176
#print axioms Erdos366.Skeleton.Neutral.states1176
