import SK334End
import SK251End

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


open PowerPrice Erdos366.Hermite
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 8500000
open scoped Matrix.Norms.L2Operator BigOperators
variable {F : Type} [Field F] [Algebra ℚ F]
open Finset

omit [Algebra ℚ F] in
theorem actual342 {r : ℝ} (hr : 0 < r) (B : ℕ) (hB : 0 < B)
    (α : ℝ) (χ : ν[r] → F) (hχ : phases209 χ)
    (τ : F →+* ℂ) (z : Option ν[r] → ℂ) (s : ν[r] → ℝ) (M : ℝ)
    (hs : ∀ i k, s (.inr (i,k)) = 0)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - r*sensorF210 P r α l)))
    (y : D → ℂ) (W : Matrix D D ℂ) (q : (D → Fin (Nat.card (P.Assign r))) → ℂ) :
    let u := fun o => τ (lift209 χ o) * z o
    let C := fun i => -(Real.log (r*(P.weight i * Real.exp (-2*α))/B))/2
    let g := (B:ℝ)*Erdos366.Change.Q (two251 C W) (one251 C y)/2 +
        (Fintype.card D : ℝ)*(1+Real.log (Nat.card (P.Assign r)))
    (∀ k, q k = (∏ i : D, PowerPrice.mark (send290 (route290 P r) (u ∘ some)) i (k i)) *
      hermiteR B y W (index250 (X:=P.Assign r) k)) →
    W.IsSymm → ‖two251 C W‖ < 1 →
    0 ≤ g ∧ (∑ᶠ k, ‖q k‖^2) ≤ Real.exp (2*g) := by
  intro u C g he hW hn
  let m := fun i => P.weight i * Real.exp (-2*α)
  have hr' (i : D) (k : Fin (Nat.card (P.Assign r))) :
      ‖send290 (route290 P r) (u ∘ some) (.inr (i,k))‖ =
        Real.exp (-r * pen (m i) r k.val) := by
    rw [send290,route290,prod_singleton]
    exact radii250 P r α χ hχ τ z s M hs hz i k
  have ha := attenuation250 (send290 (route290 P r) (u ∘ some)) m r B hr hB
    (fun i => mul_pos (P.weight_pos i) (Real.exp_pos _)) hr'
  have hq := qNonneg251 _ (one251 C y) (symm251 C W hW) hn
  constructor
  · have hl := Real.log_natCast_nonneg (Nat.card (P.Assign r))
    unfold g
    positivity
  · rw [finsum_eq_sum_of_fintype]
    refine le_trans (le_of_eq ?_) (box251 C B y W (P.Assign r) hB hW hn)
    refine sum_congr rfl fun k _ => ?_
    rw [he,norm_mul,ha,hermiteR_complex]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actual342
