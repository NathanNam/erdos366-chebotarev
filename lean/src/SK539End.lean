import SK538End
import SK436End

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

theorem sampled539 [Algebra.IsAlgebraic ℚ F] [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε)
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
    mk Z.U (fun j => pay (Z.b j) (S.lab (Z.cold v j))) -
      (show Asymptotic Z.U from P.baseline 1 H L₀ (fun j => Z.b j)) ≤
      const Z.U (P.cost L₀ 0 - P.correction v 0 β₀ + ε) := by
  filter_upwards [sample536 (F:=F) (⟨1,one_pos,0,β₀⟩ : P.Schedule v 0) hε hw hs hd,
    solve538 (B:=S.B) P ι κ M C R T] with H hH hR
  intro α η d n V hv w Y pay
  let f := fun (i : Fin 2 × I) (j : Z.I) =>
    y404 (unitSet302 (noise298 P (Z.b j)))
      (line537 P (Z.b j) ι H (n (Z.b j)) (V (Z.b j))) S.arena (w (Z.b j)) i
  refine hH L₀ ι S.arena.emb rfl f ?_
  filter_upwards [hv,eventually_all.mpr (fun i => scalar406 Z v (d i) (δ:=1) zero_lt_one)] with j hj hdj
  have hz := (S.generic_lab (Z.cold v j)).av_x (w (Z.b j))
  let p := S.lab (Z.cold v j)
  exact hR _ (Z.b_pos_real j) (α (Z.b j)) (η (Z.b j)) p.av p.ultra S.arena.emb
    (S.arena.x (w (Z.b j))) hz (n (Z.b j)) d (V (Z.b j)) hj (fun i => (hdj i).le)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sampled539
