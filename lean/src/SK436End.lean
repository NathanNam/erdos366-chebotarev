import SK434End
import SK435End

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

theorem sampled436 [Algebra.IsAlgebraic ℚ F] [Profiles] [Bose] [Costs] {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ i, (P.win (partner431 i)).cut.I ≤ (P.win i).cut.J)
    (hs : ∀ i, P.start i < P.start (partner431 i) + 1)
    (hd : ∀ i, (P.win i).d = 1) :
    ∀ᶠ H : ℝ in atTop, ∀ (α η : ℕ → ℝ) (d : F) (n : ℕ → ℕ)
      (V : ∀ k : ℕ, P.Assign (k:ℝ) → Data382 (aux342 P (k:ℝ) F) N),
      (∀ᶠ j in Z.U, (∀ x, fixed417 P (Z.b j) d (V (Z.b j) x)) ∧
        (∃ x, shared431 P (Z.b j) (V (Z.b j)) x) ∧ local431 P (Z.b j) (V (Z.b j))) →
    let w := fun k : ℕ => grid418 P κ M C R T H k (α k) (η k)
    let Y := fun k : ℕ => P.rig ι 1 H true k
    let pay := fun (k : ℕ) (p : PriceAt S.B) =>
      amount404 (Y k).trial (fun i : Fin 2 => (Y k).trial.site i)
        (unitSet302 (noise298 P k)) (output417 P k (Y k) (n k) (V k)) S.arena (w k) p
    mk Z.U (fun j => pay (Z.b j) (S.lab (Z.cold v j))) -
      (show Asymptotic Z.U from P.baseline 1 H L₀ (fun j => Z.b j)) ≤
      const Z.U (P.cost L₀ 0 - P.correction v 0 β₀ + ε) := by
  filter_upwards [sample435 (F:=F) (⟨1,one_pos,0,β₀⟩ : P.Schedule v 0) hε hw hs hd,
    reserve413 (F:=F) (B:=S.B) P κ M 1 C R T] with H hH hR
  intro α η d n V hv w Y pay
  let f := fun (i : Fin 2) (j : Z.I) =>
    y404 (unitSet302 (noise298 P (Z.b j)))
      (output417 P (Z.b j) (Y (Z.b j)) (n (Z.b j)) (V (Z.b j))) S.arena (w (Z.b j)) i
  refine hH L₀ ι S.arena.emb rfl f ?_
  refine (hv.and (scalar406 Z v d (δ:=1) zero_lt_one)).mono ?_
  intro j hj
  obtain ⟨⟨ha,⟨x,hx⟩,hl⟩,hdj⟩ := hj
  have hz := (S.generic_lab (Z.cold v j)).av_x (w (Z.b j))
  let p := S.lab (Z.cold v j)
  have he := hR _ (Z.b_pos_real j) (α (Z.b j)) (η (Z.b j)) p.av S.arena.emb
    (S.arena.x (w (Z.b j))) hz
  have hq : 1 ≤ Real.exp (1/(Z.b j:ℝ)) :=
    Real.one_le_exp_iff.mpr (by have := Z.b_pos_real j; positivity)
  exact solve434 P (Z.b j) κ M C R T H (α (Z.b j)) (η (Z.b j))
    p.av S.arena.emb (S.arena.x (w (Z.b j))) (Y (Z.b j)) (n (Z.b j))
    d (V (Z.b j)) x ha hx hl p.ultra hq hdj.le hz he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sampled436
