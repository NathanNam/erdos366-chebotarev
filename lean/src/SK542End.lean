import SK541End
import SK539End
import SK437End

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


section
open Erdos366.Prices.Cut Gauss PowerPrice Asymptotic
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open WindowPrice
variable {K X J D F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype X] [Nonempty X] {A : Env X} [Fintype J] [Fintype D] {N : ℕ}
    (P : Mux K A J D N)
    {ι : K →+* F} {S : Gauss.System ι} (Z : Gauss.Zoom S) (v : FinPlace K)
    (κ M : ℝ) (C : Fin 2 → ℝ) (R : Fin 2 → Fin (N+1) → ℝ)
    (T : Fin N → ℝ)
set_option maxHeartbeats 19000000
set_option maxRecDepth 22000
local notation "L₀" => Z.coldLab v

theorem bid542 [Profiles] [Bose] [Costs] (e : K →+* F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H in atTop, ∀ (L : ScaledModel v 0) (b : L.I → ℝ),
      (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ a : Arena F L.B, a.emb.comp e = L.emb →
        (∀ k, a.Generic (L.lab k).toPriceAt) →
        Near (P.bid 1 0 0 true e L a b H - P.baseline 1 H L b)
          (P.cost L 0 - P.correction v 0 0) ε := by
  filter_upwards [(WindowPrice.sensorFormula P).1 v 0 one_pos 0 0 hε] with H hH
  intro L b hb a he ha
  unfold WindowPrice.Mux.bid
  simp_rw [Rig.bid_eq _ (ha _)]
  exact hH true L b hb e a.emb he
    (fun k => vars (P.Assign (b k)) a (wt (P.score 1 H 0 0) (L.b k)))
    (fun k => av_vars (ha k) _)

theorem ordinary542 [Profiles] [Bose] [Costs] (hs : S.Valid) :
    Tracks (fun H => P.frozen 1 0 0 true Z H -
      (show Asymptotic Z.U from P.baseline 1 H L₀ (fun j => Z.b j))) (P.cost L₀ 0) := by
  intro ε hε
  rw [P.frozen_eq _ _ _ _ _ hs v]
  filter_upwards [bid542 P v ι hε] with H hH
  have h := hH L₀ (fun j => Z.b j) ⟨1,one_pos,fun _ => (one_mul _).symm⟩
    S.arena rfl (fun j => S.generic_lab (Z.cold v j))
  have h0 : P.correction v 0 0 = 0 := by simp [WindowPrice.Mux.correction]
  rw [h0, sub_zero] at h
  exact h

end

open Erdos366.Prices.Cut Gauss PowerPrice Asymptotic
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open WindowPrice
variable {K X J I F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype X] [Nonempty X] {A : Env X} [Fintype J] [Fintype I] {N : ℕ}
    (P : Mux K A J (Fin 2 × I) N)
    {ι : K →+* F} {S : Gauss.System ι} (Z : Gauss.Zoom S) (v : FinPlace K)
    (κ M : ℝ) (C : Fin 2 × I → ℝ) (R : Fin 2 × I → Fin (N+1) → ℝ)
    (T : Fin N → ℝ)
set_option maxHeartbeats 19000000
set_option maxRecDepth 22000
local notation "L₀" => Z.coldLab v
local notation "β₀" => beta538 κ C R T

theorem cold542 (hS : S.Valid) [Algebra.IsAlgebraic ℚ F] [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ i, (P.win (partner536 i)).cut.I ≤ (P.win i).cut.J)
    (hs : ∀ i, P.start i < P.start (partner536 i) + 1)
    (hd : ∀ i, (P.win i).d = 1) :
    ∀ᶠ H : ℝ in atTop, ∀ (α η : ℕ → ℝ) (d : I → F) (n : ℕ → ℕ)
      (V : ∀ k : ℕ, ∀ i, Mux.Assign (sub521 P i) (k:ℝ) → Data382 (aux342 (sub521 P i) (k:ℝ) F) N),
      (∀ᶠ j in Z.U, ∀ i, (∀ x, fixed417 (sub521 P i) (Z.b j) (d i) (V (Z.b j) i x)) ∧
        (∃ x, shared431 (sub521 P i) (Z.b j) (V (Z.b j) i) x) ∧ local431 (sub521 P i) (Z.b j) (V (Z.b j) i)) →
    let w := fun k : ℕ => grid522 P k C R T κ M H (α k) (η k)
    let Y := fun k : ℕ => P.rig ι 1 H true k
    let pay := fun (k : ℕ) (p : PriceAt S.B) =>
      amount404 (Y k).trial (fun i : Fin 2 × I => (Y k).trial.site i)
        (unitSet302 (noise298 P k)) (line537 P k ι H (n k) (V k)) S.arena (w k) p
    mk Z.U (fun j => pay (Z.b j) S.cold) - P.frozen 1 0 0 true Z H ≤
      const Z.U (-P.correction v 0 β₀ + ε) := by
  filter_upwards [price541 P Z v κ M C R T hS,
    sampled539 P Z v κ M C R T (half_pos hε) hw hs hd,
    ordinary542 P Z v hS _ (half_pos hε)] with H hp hu ho
  intro α η d n V hV w Y pay
  have hc := hp α η d n V (hV.mono fun _ h i => (h i).1)
  have hx := hu α η d n V hV
  exact saving437 ((sub_le_sub hc le_rfl).trans hx) ho

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bid542
#print axioms Erdos366.Skeleton.Neutral.ordinary542
#print axioms Erdos366.Skeleton.Neutral.cold542
