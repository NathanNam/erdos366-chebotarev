import SK477End
import SK237End
import SK251Rate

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
  (q : Fin 2 → Fin (N+1) → ℚ) (u : Fin N → ℚ)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
local notation "R₀" => (fun i j => (q i j:ℝ))
local notation "T₀" => (fun j => (height465 (u j):ℝ))
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (hq : ∀ i j, 0 < q i j) (hu : ∀ j, |u j| < 1)
local notation "W₀" => frame465 q u Ω hq hu

open Asymptotic WindowPrice Finset
attribute [local instance] bose

def principal478 (κ α ε δ : ℝ) :=
  κ * ((1+ε)*(𝔼 φ, base474 P q u φ) + δ) -
    κ * ∑ i, charge439 P (center469 P α) R₀ T₀ i

theorem combine478 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (κ M α ε δ : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J)
    (hs : ∀ s, P.start s < P.start (partner431 s) + 1) (hd : ∀ s, (P.win s).d = 1) :
    ∀ᶠ H : ℝ in atTop, ∀ n : ℕ, ∀ η : ℝ,
      (Asymptotic.mk Z.U fun j =>
        total476 P q u (Z.b j) ε δ κ (change477 P d q u hq hu H M κ α η n (Z.b j))) ≤
      Asymptotic.const Z.U (principal478 P q u κ α ε δ + 2*θ) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have hR (i j) : (0:ℝ) < q i j := by exact_mod_cast hq i j
  have hT (j) : (0:ℝ) < height465 (u j) := by exact_mod_cast positive465 (hu j)
  filter_upwards [actual444 P Z v₀ κ M (center469 P α) R₀ T₀
    (shared196 d K).1 hθ hp hs hd hR hT] with H hH
  intro n η
  let a := κ * ∑ i, charge439 P (center469 P α) R₀ T₀ i
  have hall : ∀ᶠ j in Z.U, ∀ φ : K →+* ℂ,
      change477 P d q u hq hu H M κ α η n (Z.b j) (InfinitePlace.mk φ) < -a + θ := by
    refine eventually_all.mpr fun φ => ?_
    exact hH (fun _ => α) (fun _ => η) (fun _ => n)
      (fun _ => mirror446 ι₀ (InfinitePlace.mk φ).embedding) W₀
  have hsmall := (tendsto_natCast_atTop_atTop.comp Z.tendsto_b).eventually (small251 P κ hθ)
  apply Asymptotic.mk_mono
  filter_upwards [hall,hsmall] with j hj hj'
  let b : ℝ := Z.b j
  have hb : 0 < b := Z.b_pos_real j
  let g := change477 P d q u hq hu H M κ α η n (Z.b j)
  have hav : (𝔼 φ : K →+* ℂ, g (InfinitePlace.mk φ)) ≤ -a + θ :=
    (expect_le_expect (s:=univ) (g:=fun _ => -a+θ) fun φ _ => (hj φ).le).trans_eq
      (Fintype.expect_const _)
  let v := ((1+ε)*(𝔼 φ, base474 P q u φ) + δ)
  let c := (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))
  change κ/b*c ≤ θ at hj'
  change κ/b*(b*v+c) + (𝔼 φ : K →+* ℂ, g (InfinitePlace.mk φ)) ≤ κ*v-a+2*θ
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ hb.ne']
  linarith only [hj',hav]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.principal478
#print axioms Erdos366.Skeleton.Neutral.combine478
