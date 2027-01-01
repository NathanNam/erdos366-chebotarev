import SK463End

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


open Gauss PowerPrice Finset WindowPrice
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
    (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
set_option maxHeartbeats 8900000

variable [CharZero F] [IsAlgClosed F] (ι : K →+* F) (W : Frame442 F N)
    {α M : ℝ} {C : Fin 2 → ℝ} {R : Fin 2 → Fin (N+1) → ℝ} {T : Fin N → ℝ}
    {r : ℝ}
set_option maxHeartbeats 17000000
set_option maxRecDepth 24000

variable {m : ℕ} (w : F) (i k : Fin 2) (p : Fin N → Fin (2*(m+1)))
  [Fintype J] (H : ℝ)
local notation "Z₀" => spin453 P b w i k p τ z
local notation "σ₀" => ev331 U₀ τ Z₀
local notation "l₀" => local333 P b (P.rig ι 1 H true b) f₀
local notation "e₀" => edge333 P b f₀
open scoped ComplexConjugate

open Erdos366.Hermite OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped BigOperators Matrix.Norms.L2Operator
variable [NumberField K] [IsGalois ℚ K] [Fintype X] [Nonempty X] (φ : K →+* ℂ)
local notation "Y₀" => recode290 (Rig.trial (P.rig ι 1 H true b)) (route290 P b)
local notation "L₀" => packet444 P b (mirror446 ι φ) W
local notation "D₀" => (MvPolynomial.X (Sum.inl none) : V₀)
local notation "Path₀" => Fin N → Fin (2*(m+1))
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000

def entry464 (x y a b c : ℂ) : ℝ :=
  ((‖a‖^2*‖x‖^2 + ‖b‖^2*‖y‖^2 - 2*((c*a*b)*x*y).re) + (‖a‖^2+‖b‖^2))/2

def bound464 (x : P.Assign b) : ℝ :=
  ((‖τ (W.r (Fin.last N))‖⁻¹)^2 + (‖τ (W.s (Fin.last N))‖⁻¹)^2)/2 +
  ∑ j : Fin N, entry464 (τ (ι ((slot430 P b 0 j x).1 : K)))
    (τ (ι ((slot430 P b 1 j x).1 : K))) (τ (ratio442 W.r W.t j))
    (τ (ratio442 W.s W.t j)) (τ (W.c j))

omit [NumberField K] [IsGalois ℚ K] [Fintype X] [Nonempty X] [Fintype J] in
theorem total464 (x : P.Assign b) (hr : r < 1) (h : sizes458 τ W R T r)
    (hz : shell455 P b z α M C R T) :
    (‖tail455 P b τ z x 0 W.r‖^2+‖tail455 P b τ z x 1 W.s‖^2)/2 +
      ((List.ofFn (rows458 P b τ z ι W hr h hz x)).map matrix296).sum =
    bound464 P b τ ι W x := by
  rw [bound464,last455 P b τ z hz,last455 P b τ z hz,List.map_ofFn,List.sum_ofFn]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Function.comp_apply]
  have he := matrixCost296 (rows458 P b τ z ι W hr h hz x j)
  rw [entry464,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm]
  exact he.symm

omit [Fintype X] [Nonempty X] in
theorem cost464 (n B : ℕ) (hB : 0 < B) (x : P.Assign b) (hw : w^(2*(m+1)) = 1)
    (hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    (hr : r < 1) (h : sizes458 τ W R T r) (hW : reality459 τ W)
    (hz : shell455 P b z α M C R T)
    {ε δ : ℝ} (hg : good450 m n (z none) (τ w) ε δ
      (tail455 P b τ z x 0 W.r) (tail455 P b τ z x 1 W.s)
      (List.ofFn (rows458 P b τ z ι W hr h hz x))) :
    (𝔼 i, 𝔼 k, 𝔼 p : Path₀, cost463 P b τ z ι W w i k p H φ n B x) <
      (B:ℝ) * ((1+ε) * bound464 P b τ ι W x + δ) +
        (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b))) := by
  have hm := average461 (m:=m) P b τ z ι W w H φ n x hw hv hp hd hr h hW hz
  dsimp only at hm
  have hc := hg.1
  rw [total464 P b τ z ι W x hr h hz] at hc
  simp only [cost463,expect_add_distrib,Fintype.expect_const,← expect_div,← mul_expect]
  rw [hm,mul_div_assoc]
  exact add_lt_add_left (mul_lt_mul_of_pos_left hc (by exact_mod_cast hB : (0:ℝ) < B)) _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.entry464
#print axioms Erdos366.Skeleton.Neutral.bound464
#print axioms Erdos366.Skeleton.Neutral.total464
#print axioms Erdos366.Skeleton.Neutral.cost464
