import SK525End
import SK526End
import SK528End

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


open PowerPrice Finset WindowPrice Gauss Erdos366.Prices.Cut Asymptotic
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J I : Type} [Field K] {A : Env X} {N : ℕ}
  (P : Mux K A J (Fin 2 × I) N) (k : I) (b : ℝ)
variable [Fintype I] [Fintype X] [Fintype J]
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "S₀" => sub521 P k
local notation "ν₁" => Var (Mux.Assign S₀ b) (Mux.Term S₀)
set_option maxHeartbeats 9500000
local notation "U₀" => noise298 P b
local notation "U₁" => noise298 S₀ b
variable {F : Type} [Field F]
local notation "V₀" => aux342 P b F
local notation "V₁" => aux342 S₀ b F
local notation "f₀" => ins331 (F:=F) U₀
local notation "f₁" => ins331 (F:=F) U₁
local notation "σ₀" => lift523 (F:=F) P k b
local notation "ρ" => Units.map (RingHom.toMonoidHom σ₀)
local notation "D₀" => (MvPolynomial.X (Sum.inl none) : V₀)
local notation "D₁" => (MvPolynomial.X (Sum.inl none) : V₁)
open scoped Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
variable [CharZero F] [IsAlgClosed F] [NumberField K] [IsGalois ℚ K]
    (ι : K →+* F) (φ : K →+* ℂ) (W : Frame442 F N) (H : ℝ)
    (n : ℕ) (x : P.Assign b)
local notation "x₁" => project521 P k b x
local notation "L₁" => packet444 S₀ b (mirror446 ι φ) W x₁

def a529 : V₀ := σ₀ (edge333 S₀ b f₁ 0 0 * ↑((L₁).r 0))
def d529 : V₀ := σ₀ (edge333 S₀ b f₁ 1 0 * ↑((L₁).s 0))
def inner529 : Raw337 V₀ := map337 σ₀ (inner460 S₀ b ι H n x₁ L₁)

variable (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ) {m : ℕ} (w : F)
    {α M r : ℝ} {C : Fin 2 → ℝ} {R : Fin 2 → Fin (N+1) → ℝ} {T : Fin N → ℝ}
local notation "z₁" => z ∘ Option.map (slot522 P k b)
def turn529 (j : cycle466 m N) := ev331 U₀ τ (fun o => τ (lift209 (phases526 P b w j) o) * z o)
local notation "φ₀" => turn529 P b τ z w
local notation "Y" => inner529 P k b ι φ W H n x

def value529 (j : cycle466 m N) :=
  value338 (z none) (map337 (φ₀ j) Y)

theorem actual529 (hw : w^(2*(m+1)) = 1)
    (hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (hp : ∀ s, (P.win (partner431 s,k)).cut.I ≤ (P.win (s,k)).cut.J)
    (hd : ∀ s, (P.win (s,k)).d = 1)
    (hr : r < 1) (h : sizes458 τ W R T r) (hW : reality459 τ W)
    (hz : shell455 S₀ b z₁ α M C R T)
    {ε δ : ℝ} (hg : good450 m n (z none) (τ w) ε δ
      (tail455 S₀ b τ z₁ x₁ 0 W.r) (tail455 S₀ b τ z₁ x₁ 1 W.s)
      (List.ofFn (rows458 S₀ b τ z₁ ι W hr h hz x₁))) :
    (∀ j : cycle466 m N, ‖(Real.exp (-C 0):ℂ)*φ₀ j (a529 P k b ι φ W x)‖ = 1 ∧
      ‖(Real.exp (-C 1):ℂ)*φ₀ j (d529 P k b ι φ W x)‖ = 1 ∧
      ‖block341 (z none) (map337 (φ₀ j) Y)‖ < 1) ∧
    (𝔼 i, 𝔼 l, 𝔼 p : Fin N → Fin (2*(m+1)),
      value529 P k b ι φ W H n x τ z w (i,l,p)) / 2 ≤
        (1+ε)*bound464 S₀ b τ ι W x₁ + δ := by
  constructor
  · intro j
    simp only [a529,d529,inner529,turn529,raw525,eval523,spin526]
    exact local528 S₀ b τ z₁ ι W w j.1 j.2.1 j.2.2 H φ n x₁ hw hv hp hd hr h hW hz hg
  · simp only [value529,inner529,turn529,raw525,spin526]
    exact mean528 (m:=m) S₀ b τ z₁ ι W w H φ n x₁ hw hv hp hd hr h hW hz hg

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.a529
#print axioms Erdos366.Skeleton.Neutral.d529
#print axioms Erdos366.Skeleton.Neutral.inner529
#print axioms Erdos366.Skeleton.Neutral.turn529
#print axioms Erdos366.Skeleton.Neutral.value529
#print axioms Erdos366.Skeleton.Neutral.actual529
