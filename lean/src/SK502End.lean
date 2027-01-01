import SK501End
import SK478End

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


open Gauss PowerPrice OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators
attribute [local instance] Cone.costs
variable {K X J : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) N) (d : PairData181)
  (q : InfinitePlace K → Fin 2 → Fin (N+1) → ℚ) (u : InfinitePlace K → Fin N → ℚ)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000

open Finset

variable (hq : ∀ v i j, 0 < q v i j) (hu : ∀ v j, |u v j| < 1)
local notation "W[" v "]" => frame465 (q v) (u v) Ω (hq v) (hu v)
local notation "R[" v "]" => (fun i j => (q v i j:ℝ))
local notation "T[" v "]" => (fun j => (height465 (u v j):ℝ))

open Asymptotic WindowPrice
attribute [local instance] bose

def paid502 (α : ℝ) (v : InfinitePlace K) :=
  ∑ i, charge439 P (center469 P α) R[v] T[v] i

def principal502 (κ α ε δ : ℝ) :=
  κ * ((1+ε)*(𝔼 φ, localBase500 P q u φ) + δ) -
    𝔼 φ : K →+* ℂ, κ * paid502 P q u α (InfinitePlace.mk φ)

theorem combine502 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (κ M α ε δ : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J)
    (hs : ∀ s, P.start s < P.start (partner431 s) + 1) (hd : ∀ s, (P.win s).d = 1) :
    ∀ᶠ H : ℝ in atTop, ∀ n : ℕ, ∀ η : ℝ,
      (Asymptotic.mk Z.U fun j =>
        total500 P q u (Z.b j) ε δ κ (change501 P d q u hq hu H M κ α η n (Z.b j))) ≤
      Asymptotic.const Z.U (principal502 P q u κ α ε δ + 2*θ) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have hR (v i j) : (0:ℝ) < q v i j := by exact_mod_cast hq v i j
  have hT (v j) : (0:ℝ) < height465 (u v j) := by exact_mod_cast positive465 (hu v j)
  filter_upwards [Filter.eventually_all.mpr fun v =>
    actual444 P Z v₀ κ M (center469 P α) R[v] T[v]
      (shared196 d K).1 hθ hp hs hd (hR v) (hT v)] with H hH
  intro n η
  let a := fun φ : K →+* ℂ => κ * paid502 P q u α (InfinitePlace.mk φ)
  have hall : ∀ᶠ j in Z.U, ∀ φ : K →+* ℂ,
      change501 P d q u hq hu H M κ α η n (Z.b j) (InfinitePlace.mk φ) < -a φ + θ := by
    refine eventually_all.mpr fun φ => ?_
    let v := InfinitePlace.mk φ
    exact hH v (fun _ => α) (fun _ => η) (fun _ => n) (fun _ => mirror446 ι₀ v.embedding) W[v]
  have hsmall := (tendsto_natCast_atTop_atTop.comp Z.tendsto_b).eventually (small251 P κ hθ)
  apply Asymptotic.mk_mono
  filter_upwards [hall,hsmall] with j hj hj'
  let b : ℝ := Z.b j
  have hb : 0 < b := Z.b_pos_real j
  let g := change501 P d q u hq hu H M κ α η n (Z.b j)
  have hav : (𝔼 φ : K →+* ℂ, g (InfinitePlace.mk φ)) ≤ -(𝔼 φ, a φ) + θ := by
    refine (expect_le_expect (s:=univ) (g:=fun φ => -a φ+θ) fun φ _ => (hj φ).le).trans_eq ?_
    rw [expect_add_distrib,Fintype.expect_const,expect_neg_distrib]
  let v := ((1+ε)*(𝔼 φ, localBase500 P q u φ) + δ)
  let c := (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))
  change κ/b*c ≤ θ at hj'
  change κ/b*(b*v+c) + (𝔼 φ : K →+* ℂ, g (InfinitePlace.mk φ)) ≤ κ*v-(𝔼 φ, a φ)+2*θ
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ hb.ne']
  linarith only [hj',hav]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.paid502
#print axioms Erdos366.Skeleton.Neutral.principal502
#print axioms Erdos366.Skeleton.Neutral.combine502
