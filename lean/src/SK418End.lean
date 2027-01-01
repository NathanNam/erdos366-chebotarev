import SK418Grid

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
variable {K X J : Type} [Field K] {A : Env X} {N : ℕ}
  (P : WindowPrice.Mux K A J (Fin 2) N)
  {F B : Type} [Field F] [Field B]
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 11000000
set_option maxRecDepth 14000

variable [NumberField K] [CharZero F] [Algebra.IsAlgebraic ℚ F]
  [Fintype X] [Nonempty X] [Fintype J] {ι : K →+* F} {S : Gauss.System ι}
  (Z : Gauss.Zoom S) (v : FinPlace K)

theorem price418 (hS : S.Valid) (κ M : ℝ) (C : Fin 2 → ℝ)
    (R₀ : Fin 2 → Fin (N+1) → ℝ) (T : Fin N → ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ (α ε : ℕ → ℝ) (d : F)
      (R : ∀ k : ℕ, Rig F (P.Assign (k:ℝ)) P.Term)
      (n : ℕ → ℕ) (V : ∀ k : ℕ, P.Assign (k:ℝ) → Data382 (aux342 P (k:ℝ) F) N),
      (∀ᶠ j in Z.U, ∀ x, fixed417 P (Z.b j) d (V (Z.b j) x)) →
    let w := fun k : ℕ => grid418 P κ M C R₀ T H k (α k) (ε k)
    let pay := fun (k : ℕ) (p : PriceAt S.B) =>
      amount404 (R k).trial (fun i : Fin 2 => (R k).trial.site i)
        (unitSet302 (noise298 P k)) (output417 P k (R k) (n k) (V k)) S.arena (w k) p
    mk Z.U (fun j => pay (Z.b j) S.cold) ≤
      mk Z.U (fun j => pay (Z.b j) (S.lab (Z.cold v j))) := by
  filter_upwards [radius418 (F:=F) (B:=S.B) P κ M C R₀ T] with H hH
  intro α ε d R n V hv w pay
  refine powers405 (ν:=fun k : ℕ => Option ν[(k:ℝ)])
    (μ:=fun k : ℕ => ν[(k:ℝ)]) (X:=fun k : ℕ => P.Assign (k:ℝ))
    Z v (fun k => (R k).trial) (fun k (i : Fin 2) => (R k).trial.site i)
    (fun k => unitSet302 (noise298 P k))
    (fun k => output417 P k (R k) (n k) (V k)) w hS ?_ ?_ ?_
  · exact Eventually.of_forall fun j => zero418 P κ M C R₀ T H (Z.b j) (α (Z.b j)) (ε (Z.b j))
  · filter_upwards [hv] with j hj
    exact hH _ (Z.b_pos_real j) (α (Z.b j)) (ε (Z.b j)) (R (Z.b j)) (n (Z.b j)) d (V (Z.b j)) hj S.arena S.cold
      S.generic_cold ((scalar255 S d).trans (Real.one_le_exp_iff.mpr
        (div_nonneg zero_le_one (Z.b_pos_real j).le)))
  · filter_upwards [hv,scalar406 Z v d (δ:=1) zero_lt_one] with j hj hd
    exact hH _ (Z.b_pos_real j) (α (Z.b j)) (ε (Z.b j)) (R (Z.b j)) (n (Z.b j)) d (V (Z.b j)) hj S.arena (S.lab (Z.cold v j))
      (S.generic_lab (Z.cold v j)) hd.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.price418
