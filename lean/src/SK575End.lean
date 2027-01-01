import SK574End
import SK542End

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
set_option maxHeartbeats 19000000
set_option maxRecDepth 22000
local notation "P₁" => shuffle565 P p
local notation "L₀" => Z.coldLab v
local notation "ν[" a "]" => Var (P.Assign a) P.Term
omit [Fintype X] [Nonempty X] [Fintype J] [NumberField K] in
theorem zero575 (H b α ε : ℝ) :
    ∀ o ∈ unitSet302 (noise298 P b), grid571 P p b C R T κ M H α ε o = 0 := by
  intro o ho
  obtain ⟨j,hj,rfl⟩ := mem302 ho
  change modeW291 P b true (sensorW210 P H b α ε) j + κ/b * shift571 P p b C R T j = 0
  rw [quiet298 P H b α ε j hj,noise571 P p b C R T j hj,mul_zero,add_zero]

local notation "β₀" => beta574 p κ C R T

theorem sampled575 [Algebra.IsAlgebraic ℚ F] [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ i, (P.win (partner574 p i)).cut.I ≤ (P.win i).cut.J)
    (hs : ∀ i, P.start i < P.start (partner574 p i) + 1)
    (hd : ∀ i, (P.win i).d = 1) :
    ∀ᶠ H : ℝ in atTop, ∀ (α η : ℕ → ℝ) (d : I → F) (n : ℕ → ℕ)
      (V : ∀ k : ℕ, ∀ i, Mux.Assign (sub521 P₁ i) (k:ℝ) → Data382 (aux342 (sub521 P₁ i) (k:ℝ) F) N),
      (∀ᶠ j in Z.U, ∀ i, (∀ x, fixed417 (sub521 P₁ i) (Z.b j) (d i) (V (Z.b j) i x)) ∧
        (∃ x, shared431 (sub521 P₁ i) (Z.b j) (V (Z.b j) i) x) ∧ local431 (sub521 P₁ i) (Z.b j) (V (Z.b j) i)) →
    let w := fun k : ℕ => grid571 P p k C R T κ M H (α k) (η k)
    let Y := fun k : ℕ => P.rig ι 1 H true k
    let pay := fun (k : ℕ) (point : PriceAt S.B) =>
      amount404 (Y k).trial (fun i : D => (Y k).trial.site i)
        (unitSet302 (noise298 P k)) (line572 P p ι k H (n k) (V k)) S.arena (w k) point
    mk Z.U (fun j => pay (Z.b j) (S.lab (Z.cold v j))) -
      (show Asymptotic Z.U from P.baseline 1 H L₀ (fun j => Z.b j)) ≤
      const Z.U (P.cost L₀ 0 - P.correction v 0 β₀ + ε) := by
  filter_upwards [sample574 (F:=F) (⟨1,one_pos,0,β₀⟩ : P.Schedule v 0) (partner574 p) hε hw hs hd,
    solve574 (B:=S.B) P p ι κ M C R T] with H hH hR
  intro α η d n V hv w Y pay
  let f := fun (i : D) (j : Z.I) =>
    y404 (unitSet302 (noise298 P (Z.b j)))
      (line572 P p ι (Z.b j) H (n (Z.b j)) (V (Z.b j))) S.arena (w (Z.b j)) i
  refine hH L₀ ι S.arena.emb rfl f ?_
  filter_upwards [hv,eventually_all.mpr (fun i => scalar406 Z v (d i) (δ:=1) zero_lt_one)] with j hj hdj
  have hz := (S.generic_lab (Z.cold v j)).av_x (w (Z.b j))
  let p := S.lab (Z.cold v j)
  exact hR _ (Z.b_pos_real j) (α (Z.b j)) (η (Z.b j)) p.av p.ultra S.arena.emb
    (S.arena.x (w (Z.b j))) hz (n (Z.b j)) d (V (Z.b j)) hj (fun i => (hdj i).le)

theorem price575 [Algebra.IsAlgebraic ℚ F] (hS : S.Valid) :
    ∀ᶠ H : ℝ in atTop, ∀ (α η : ℕ → ℝ) (d : I → F) (n : ℕ → ℕ)
      (V : ∀ k : ℕ, ∀ i, Mux.Assign (sub521 P₁ i) (k:ℝ) → Data382 (aux342 (sub521 P₁ i) (k:ℝ) F) N),
      (∀ᶠ j in Z.U, ∀ i x, fixed417 (sub521 P₁ i) (Z.b j) (d i) (V (Z.b j) i x)) →
    let w := fun k : ℕ => grid571 P p k C R T κ M H (α k) (η k)
    let Y := fun k : ℕ => P.rig ι 1 H true k
    let pay := fun (k : ℕ) (point : PriceAt S.B) =>
      amount404 (Y k).trial (fun i : D => (Y k).trial.site i)
        (unitSet302 (noise298 P k)) (line572 P p ι k H (n k) (V k)) S.arena (w k) point
    mk Z.U (fun j => pay (Z.b j) S.cold) ≤
      mk Z.U (fun j => pay (Z.b j) (S.lab (Z.cold v j))) := by
  filter_upwards [radius572 (B:=S.B) P p ι κ M C R T] with H hH
  intro α η d n V hv w Y pay
  refine powers405 (ν:=fun k : ℕ => Option ν[(k:ℝ)])
    (μ:=fun k : ℕ => ν[(k:ℝ)]) (X:=fun k : ℕ => P.Assign (k:ℝ))
    Z v (fun k => (Y k).trial) (fun k (i : D) => (Y k).trial.site i)
    (fun k => unitSet302 (noise298 P k))
    (fun k => line572 P p ι k H (n k) (V k)) w hS ?_ ?_ ?_
  · exact Eventually.of_forall fun j =>
      zero575 P p κ M C R T H (Z.b j) (α (Z.b j)) (η (Z.b j))
  · filter_upwards [hv] with j hj
    exact hH _ (Z.b_pos_real j) (α (Z.b j)) (η (Z.b j)) (n (Z.b j)) d (V (Z.b j))
      hj S.arena S.cold S.generic_cold (fun k => (scalar255 S (d k)).trans
        (Real.one_le_exp_iff.mpr (div_nonneg zero_le_one (Z.b_pos_real j).le)))
  · filter_upwards [hv,eventually_all.mpr (fun i => scalar406 Z v (d i) (δ:=1) zero_lt_one)]
      with j hj hd
    exact hH _ (Z.b_pos_real j) (α (Z.b j)) (η (Z.b j)) (n (Z.b j)) d (V (Z.b j))
      hj S.arena (S.lab (Z.cold v j)) (S.generic_lab (Z.cold v j)) (fun i => (hd i).le)

theorem cold575 (hS : S.Valid) [Algebra.IsAlgebraic ℚ F] [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ i, (P.win (partner574 p i)).cut.I ≤ (P.win i).cut.J)
    (hs : ∀ i, P.start i < P.start (partner574 p i) + 1)
    (hd : ∀ i, (P.win i).d = 1) :
    ∀ᶠ H : ℝ in atTop, ∀ (α η : ℕ → ℝ) (d : I → F) (n : ℕ → ℕ)
      (V : ∀ k : ℕ, ∀ i, Mux.Assign (sub521 P₁ i) (k:ℝ) → Data382 (aux342 (sub521 P₁ i) (k:ℝ) F) N),
      (∀ᶠ j in Z.U, ∀ i, (∀ x, fixed417 (sub521 P₁ i) (Z.b j) (d i) (V (Z.b j) i x)) ∧
        (∃ x, shared431 (sub521 P₁ i) (Z.b j) (V (Z.b j) i) x) ∧ local431 (sub521 P₁ i) (Z.b j) (V (Z.b j) i)) →
    let w := fun k : ℕ => grid571 P p k C R T κ M H (α k) (η k)
    let Y := fun k : ℕ => P.rig ι 1 H true k
    let pay := fun (k : ℕ) (point : PriceAt S.B) =>
      amount404 (Y k).trial (fun i : D => (Y k).trial.site i)
        (unitSet302 (noise298 P k)) (line572 P p ι k H (n k) (V k)) S.arena (w k) point
    mk Z.U (fun j => pay (Z.b j) S.cold) - P.frozen 1 0 0 true Z H ≤
      const Z.U (-P.correction v 0 β₀ + ε) := by
  filter_upwards [price575 P p Z v κ M C R T hS,
    sampled575 P p Z v κ M C R T (half_pos hε) hw hs hd,
    ordinary542 P Z v hS _ (half_pos hε)] with H hp hu ho
  intro α η d n V hV w Y pay
  have hc := hp α η d n V (hV.mono fun _ h i => (h i).1)
  have hx := hu α η d n V hV
  exact saving437 ((sub_le_sub hc le_rfl).trans hx) ho

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.zero575
#print axioms Erdos366.Skeleton.Neutral.sampled575
#print axioms Erdos366.Skeleton.Neutral.price575
#print axioms Erdos366.Skeleton.Neutral.cold575
