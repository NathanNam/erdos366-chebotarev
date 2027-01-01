import SK575End
import SK544End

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
variable {K X J I D F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype X] [Nonempty X] {A : Env X} [Fintype J] [Fintype I] [Fintype D] {N : ℕ}
    (P : Mux K A J D N) (p : (Fin 2 × I) ≃ D)
    {ι : K →+* F} {S : Gauss.System ι} (Z : Gauss.Zoom S) (v : FinPlace K)
    (κ M : ℝ) (C : Fin 2 × I → ℝ) (R : Fin 2 × I → Fin (N+1) → ℝ)
    (T : Fin N → ℝ)
set_option maxHeartbeats 9800000
set_option maxRecDepth 22000
local notation "P₁" => shuffle565 P p
local notation "L₀" => Z.coldLab v
local notation "β₀" => beta574 p κ C R T

local notation "A[" k "]" => sub521 P₁ k


omit [Fintype X] [Fintype J] [Nonempty X] in
theorem total576 (hR : ∀ i j, 0 < R i j) (hT : ∀ j, 0 < T j) :
    P.correction v 0 β₀ = κ * ∑ i, charge543 P₁ C R T i := by
  rw [← total543 P₁ v κ C R T hR hT, Mux.correction, Mux.correction]
  symm
  refine Fintype.sum_equiv p _ _ fun i => ?_
  simp only [beta574,Equiv.symm_apply_apply]
  rfl

variable [Algebra.IsAlgebraic ℚ F]

include v in
theorem gap576 (hS : S.Valid) [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ i, (P.win (partner574 p i)).cut.I ≤ (P.win i).cut.J)
    (hs : ∀ i, P.start i < P.start (partner574 p i) + 1)
    (hd : ∀ i, (P.win i).d = 1)
    (hR : ∀ i j, 0 < R i j) (hT : ∀ j, 0 < T j) :
    ∀ᶠ H : ℝ in atTop, ∀ (α η : ℕ → ℝ) (d : I → F) (n : ℕ → ℕ)
      (V : ∀ k : ℕ, ∀ i, Mux.Assign (sub521 P₁ i) (k:ℝ) → Data382 (aux342 (sub521 P₁ i) (k:ℝ) F) N),
      (∀ᶠ j in Z.U, ∀ i, (∀ x, fixed417 (sub521 P₁ i) (Z.b j) (d i) (V (Z.b j) i x)) ∧
        (∃ x, shared431 (sub521 P₁ i) (Z.b j) (V (Z.b j) i) x) ∧ local431 (sub521 P₁ i) (Z.b j) (V (Z.b j) i)) →
    let w := fun k : ℕ => grid571 P p k C R T κ M H (α k) (η k)
    let Y := fun k : ℕ => P.rig ι 1 H true k
    let pay := fun (k : ℕ) (point : PriceAt S.B) =>
      amount404 (Y k).trial (fun i : D => (Y k).trial.site i)
        (unitSet302 (noise298 P k)) (line572 P p ι k H (n k) (V k)) S.arena (w k) point
    ∀ᶠ j in Z.U, pay (Z.b j) S.cold -
      (Y (Z.b j)).cold S (wt (P.score 1 H 0 0) (Z.b j)) <
      -(κ * ∑ i, charge543 P₁ C R T i) + ε := by
  filter_upwards [cold575 P p Z v κ M C R T hS (half_pos hε) hw hs hd] with H hH
  intro α η d n V hV w Y pay
  rw [← total576 P p v κ C R T hR hT]
  exact finite439 hε (hH α η d n V hV)

include v in
theorem actual576 (hS : S.Valid) [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ i, (Mux.win P₁ (partner536 i)).cut.I ≤ (Mux.win P₁ i).cut.J)
    (hs : ∀ i, Mux.start P₁ i < Mux.start P₁ (partner536 i) + 1)
    (hd : ∀ i, (Mux.win P₁ i).d = 1)
    (hR : ∀ i j, 0 < R i j) (hT : ∀ j, 0 < T j) :
    ∀ᶠ H : ℝ in atTop, ∀ (α η : ℕ → ℝ) (n : ℕ → ℕ) (e : ℕ → K →+* F)
      (G : I → Frame442 F N),
    let V := fun (k : ℕ) (i : I) => packet444 A[i] k (e k) (G i)
    let w := fun k : ℕ => grid571 P p k C R T κ M H (α k) (η k)
    let Y := fun k : ℕ => P.rig ι 1 H true k
    let pay := fun (k : ℕ) (point : PriceAt S.B) =>
      amount404 (Y k).trial (fun i : D => (Y k).trial.site i)
        (unitSet302 (noise298 P k)) (line572 P p ι k H (n k) (V k)) S.arena (w k) point
    ∀ᶠ j in Z.U, pay (Z.b j) S.cold -
      (Y (Z.b j)).cold S (wt (P.score 1 H 0 0) (Z.b j)) <
      -(κ * ∑ i, charge543 P₁ C R T i) + ε := by
  have hw' (i : D) : (P.win (partner574 p i)).cut.I ≤ (P.win i).cut.J := by
    obtain ⟨j,rfl⟩ := p.surjective i
    rw [partner574,Equiv.symm_apply_apply]
    exact hw j
  have hs' (i : D) : P.start i < P.start (partner574 p i) + 1 := by
    obtain ⟨j,rfl⟩ := p.surjective i
    rw [partner574,Equiv.symm_apply_apply]
    exact hs j
  have hd' (i : D) : (P.win i).d = 1 := by
    obtain ⟨j,rfl⟩ := p.surjective i
    exact hd j
  filter_upwards [gap576 P p Z v κ M C R T hS hε hw' hs' hd' hR hT] with H hH
  intro α η n e G V
  choose d _ h using fun i => fixed444 A[i] (G i)
  refine hH α η d n V (.of_forall fun j i => ?_)
  exact ⟨h i _ _,⟨Classical.ofNonempty, shared444 A[i] _ _ (G i) _⟩,local444 A[i] _ _ (G i)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.total576
#print axioms Erdos366.Skeleton.Neutral.gap576
#print axioms Erdos366.Skeleton.Neutral.actual576
