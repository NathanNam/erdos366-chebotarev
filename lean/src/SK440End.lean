import SK438End
import SK439End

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


open Erdos366.Prices.Cut Gauss PowerPrice Asymptotic
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open WindowPrice
variable {K X J F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype X] [Nonempty X] {A : Env X} [Fintype J] {N : ℕ}
    (P : Mux K A J (Fin 2) N)
    {ι : K →+* F} {S : Gauss.System ι} (Z : Gauss.Zoom S) (v : FinPlace K)
    (κ M : ℝ) (C : Fin 2 → ℝ) (R : Fin 2 → Fin (N+1) → ℝ)
    (T : Fin N → ℝ)
set_option maxHeartbeats 19000000
set_option maxRecDepth 22000
local notation "L₀" => Z.coldLab v
local notation "β₀" => beta433 κ C R T

variable [Algebra.IsAlgebraic ℚ F]

include v in
theorem gap440 (hS : S.Valid) [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ i, (P.win (partner431 i)).cut.I ≤ (P.win i).cut.J)
    (hs : ∀ i, P.start i < P.start (partner431 i) + 1)
    (hd : ∀ i, (P.win i).d = 1)
    (hR : ∀ i j, 0 < R i j) (hT : ∀ j, 0 < T j) :
    ∀ᶠ H : ℝ in atTop, ∀ (α η : ℕ → ℝ) (d : F) (n : ℕ → ℕ)
      (V : ∀ k : ℕ, P.Assign (k:ℝ) → Data382 (aux342 P (k:ℝ) F) N),
      (∀ᶠ j in Z.U, (∀ x, fixed417 P (Z.b j) d (V (Z.b j) x)) ∧
        (∃ x, shared431 P (Z.b j) (V (Z.b j)) x) ∧ local431 P (Z.b j) (V (Z.b j))) →
    let w := fun k : ℕ => grid418 P κ M C R T H k (α k) (η k)
    let Y := fun k : ℕ => P.rig ι 1 H true k
    let pay := fun (k : ℕ) (p : PriceAt S.B) =>
      amount404 (Y k).trial (fun i : Fin 2 => (Y k).trial.site i)
        (unitSet302 (noise298 P k)) (output417 P k (Y k) (n k) (V k)) S.arena (w k) p
    ∀ᶠ j in Z.U, pay (Z.b j) S.cold -
      (Y (Z.b j)).cold S (wt (P.score 1 H 0 0) (Z.b j)) <
      -(κ * ∑ i, charge439 P C R T i) + ε := by
  filter_upwards [cold438 P Z v κ M C R T hS (half_pos hε) hw hs hd] with H hH
  intro α η d n V hV w Y pay
  rw [← total439 P v κ C R T hR hT]
  exact finite439 hε (hH α η d n V hV)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gap440
