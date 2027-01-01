import SK288Bound
import SK288Monotone
import SK287End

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


open PowerPrice Gauss Finset Asymptotic Real
section General
variable {D A B₀ : Type} [Field A] {ι : D → Type}
  [Fintype D] [∀ i, Fintype (ι i)] [Finite B₀]
  {K : Type} [Field K] [NumberField K]
  {e : K →+* A} {P : Gauss.System e} (Z : Gauss.Zoom P)
  {X : ℕ → Type} (R : ∀ n, Rig A (X n) ι) [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
  (path : ∀ s, ι s → Finset B₀) (Q : ∀ s, ι s → ℝ) (u : ℕ → B₀ → ℝ)

/-- Push cold prices into the zoom laboratory with the actual path variables. -/
theorem push288 (v : FinPlace K) (h : P.Valid) (f : ℕ → D → ℕ → ℝ)
    (hf : ∀ n s, f n s 0 = 0) :
    (mk Z.U fun j => P.coldPrice (lifted287 (R (Z.b j)) path)
      (weight287 path (wt Q (Z.b j)) (u (Z.b j)) (f (Z.b j)))) =
    mk Z.U fun j => (R (Z.b j)).charge (P.lab (Z.cold v j)) P.arena.emb
      (vars287 (X:=X (Z.b j)) path P.arena (wt Q (Z.b j)) (u (Z.b j))) (f (Z.b j)) := by
  simp_rw [← charge287 _ path (P.generic_lab _) _ _ (hf _)]
  exact mk_eq.mpr (Z.loss_cold h v (fun n => lifted287 (R n) path)
    (fun n => weight287 path (wt Q n) (u n) (f n)))

theorem penalty288 [CharZero A] [IsAlgClosed A] [Degree.PenaltyTheory]
    (v : FinPlace K) (h : P.Valid)
    (I : D → Sector) (ht : ∀ n, (R n).Typed I)
    {H : D → ℝ} (hH : ∀ s, 0 < H s) (htop : ∀ n, (R n).top = H)
    {a m : D → ℝ} (ha : ∀ s, 0 < a s) (hm : ∀ s, 0 < m s)
    (hme : ∀ s, H s * (I s).mass / a s = m s)
    (hQ : ∀ s i, a s < Q s i) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (mk Z.U fun j =>
      P.coldPrice (lifted287 (R (Z.b j)) path)
        (weight287 path (wt Q (Z.b j)) (u (Z.b j)) 0) -
      P.coldPrice (lifted287 (R (Z.b j)) path)
        (weight287 path (wt Q (Z.b j)) (u (Z.b j)) (charges m α (Z.b j) ε))) ≤
      const Z.U (ε * ∑ s, m s * lossRate α) := by
  rw [mk_sub, push288 Z R path Q u v h (fun _ => 0) (fun _ _ => rfl),
      push288 Z R path Q u v h (fun n => charges m α n ε) (fun _ _ => charges_zero ..)]
  refine loss288 Z.U (Z.coldLab v).lab (fun j => Z.b j) Z.b_pos_real (Z.coldLab v).rate
    (fun j => R (Z.b j)) I (fun _ => ht _) hH (fun _ => htop _) ha hm hme
    P.arena.emb (fun j => vars287 (X:=X (Z.b j)) path P.arena (wt Q (Z.b j)) (u (Z.b j))) ?_ α hε
  intro j s i
  change (P.lab (Z.cold v j)).av _ < _
  erw [modulus287 path (P.generic_lab _), exp_lt_exp, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (hQ ..) (Z.b_pos_real j)
end General

open Erdos366.Prices.Cut
attribute [local instance] Cone.costs
variable {K X J D F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {e : K →+* F} {U : Gauss.System e} (Z : Gauss.Zoom U)
    [Finite X] [Nonempty X] [Fintype J] [Fintype D]
    {A : Env X} {N : ℕ} (P : WindowPrice.Mux K A J D N)

def coldChain288 (T b : ℝ) (f : D → ℕ → ℝ) : ℝ :=
  U.coldPrice (lifted287 (P.rig e 1 T true b) (chain287 P))
    (weight287 (chain287 P) (wt (P.score 1 T 0 0) b)
      (increment287 (edgeScores287 P T b 0)) f)

/-- Same loss rate for every chain length. The threshold comes from
the original floor-score bound and is independent of the penalties. -/
theorem chainLoss288 (v₀ : FinPlace K) (hs : U.Valid) :
    ∀ᶠ T : ℝ in atTop, ∀ α ε : ℝ, 0 < ε →
    (mk Z.U fun j =>
      coldChain288 (U:=U) P T (Z.b j) 0 -
      coldChain288 (U:=U) P T (Z.b j) (charges P.weight α (Z.b j) ε)) ≤
      const Z.U (ε * ∑ s, P.weight s * lossRate α) := by
  have := bose
  have := Degree.penaltyTheory
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt one_pos 0 0] with T hT he
  intro α ε hε
  refine penalty288 Z (fun n => P.rig e 1 T true n) (chain287 P) (P.score 1 T 0 0)
    (fun n => increment287 (edgeScores287 P T n 0)) v₀ hs P.sector
    (fun _ => P.rig_typed _ _ _ _ _) (fun _ => WindowPrice.Mux.height_pos one_pos hT)
    (fun _ => rfl) (P.floorScore_pos one_pos hT) P.weight_pos (fun i => ?_) he α hε
  exact mul_div_mul_left _ _ (WindowPrice.Mux.height_pos one_pos hT).ne'

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.push288
#print axioms Erdos366.Skeleton.Neutral.penalty288
#print axioms Erdos366.Skeleton.Neutral.coldChain288
#print axioms Erdos366.Skeleton.Neutral.chainLoss288
