import SK540End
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
local notation "ν[" a "]" => Var (P.Assign a) P.Term
variable [Algebra.IsAlgebraic ℚ F]

theorem price541 (hS : S.Valid) :
    ∀ᶠ H : ℝ in atTop, ∀ (α η : ℕ → ℝ) (d : I → F) (n : ℕ → ℕ)
      (V : ∀ k : ℕ, ∀ i, Mux.Assign (sub521 P i) (k:ℝ) → Data382 (aux342 (sub521 P i) (k:ℝ) F) N),
      (∀ᶠ j in Z.U, ∀ i x, fixed417 (sub521 P i) (Z.b j) (d i) (V (Z.b j) i x)) →
    let w := fun k : ℕ => grid522 P k C R T κ M H (α k) (η k)
    let Y := fun k : ℕ => P.rig ι 1 H true k
    let pay := fun (k : ℕ) (p : PriceAt S.B) =>
      amount404 (Y k).trial (fun i : Fin 2 × I => (Y k).trial.site i)
        (unitSet302 (noise298 P k)) (line537 P k ι H (n k) (V k)) S.arena (w k) p
    mk Z.U (fun j => pay (Z.b j) S.cold) ≤
      mk Z.U (fun j => pay (Z.b j) (S.lab (Z.cold v j))) := by
  filter_upwards [radius540 (B:=S.B) P ι κ M C R T] with H hH
  intro α η d n V hv w Y pay
  refine powers405 (ν:=fun k : ℕ => Option ν[(k:ℝ)])
    (μ:=fun k : ℕ => ν[(k:ℝ)]) (X:=fun k : ℕ => P.Assign (k:ℝ))
    Z v (fun k => (Y k).trial) (fun k (i : Fin 2 × I) => (Y k).trial.site i)
    (fun k => unitSet302 (noise298 P k))
    (fun k => line537 P k ι H (n k) (V k)) w hS ?_ ?_ ?_
  · exact Eventually.of_forall fun j =>
      zero540 P κ M C R T H (Z.b j) (α (Z.b j)) (η (Z.b j))
  · filter_upwards [hv] with j hj
    exact hH _ (Z.b_pos_real j) (α (Z.b j)) (η (Z.b j)) (n (Z.b j)) d (V (Z.b j))
      hj S.arena S.cold S.generic_cold (fun k => (scalar255 S (d k)).trans
        (Real.one_le_exp_iff.mpr (div_nonneg zero_le_one (Z.b_pos_real j).le)))
  · filter_upwards [hv,eventually_all.mpr (fun i => scalar406 Z v (d i) (δ:=1) zero_lt_one)]
      with j hj hd
    exact hH _ (Z.b_pos_real j) (α (Z.b j)) (η (Z.b j)) (n (Z.b j)) d (V (Z.b j))
      hj S.arena (S.lab (Z.cold v j)) (S.generic_lab (Z.cold v j)) (fun i => (hd i).le)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.price541
