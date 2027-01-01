import SK529End
import SK527End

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
  (P : Mux K A J (Fin 2 × I) N) (b : ℝ)
variable [Fintype I] [Fintype X] [Fintype J]
local notation "ν₀" => Var (P.Assign b) P.Term

variable [Nonempty X]
open scoped Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 10500000
set_option maxRecDepth 30000
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [NumberField K] [IsGalois ℚ K]
    (ι : K →+* F) (φ : K →+* ℂ) (W : I → Frame442 F N) (H : ℝ)
    (n : ℕ) (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ) {m : ℕ} (w : F)
    {α M : ℝ} {r : I → ℝ} {C : Fin 2 × I → ℝ}
    {R : Fin 2 × I → Fin (N+1) → ℝ} {T : Fin N → ℝ}
local notation "Z[" k "]" => z ∘ Option.map (slot522 P k b)
local notation "A[" k "]" => sub521 P k
local notation "φ₀" => turn529 P b τ z w

theorem batch530 (B : ℕ) (a : ℝ) (hw : w^(2*(m+1)) = 1)
    (hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (hp : ∀ k s, (P.win (partner431 s,k)).cut.I ≤ (P.win (s,k)).cut.J)
    (hd : ∀ k s, (P.win (s,k)).d = 1)
    (hr : ∀ k, r k < 1) (h : ∀ k, sizes458 τ (W k) (fun i => R (i,k)) T (r k))
    (hW : ∀ k, reality459 τ (W k))
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l =>
      shift384 P b C R T l - b*sensorF210 P b α l)))
    {ε δ : ℝ} (hg : ∀ k x, good450 m n (z none) (τ w) ε δ
      (tail455 A[k] b τ Z[k] x 0 (W k).r) (tail455 A[k] b τ Z[k] x 1 (W k).s)
      (List.ofFn (rows458 A[k] b τ Z[k] ι (W k) (hr k) (h k)
        (shell522 P k b C R T α M z hz) x))) :
    letI := Fintype.ofFinite (P.Assign b)
    (∀ (x : P.Assign b) (j : cycle466 m N) (k : I),
      ‖(Real.exp (-C (0,k)):ℂ)*φ₀ j (a529 P k b ι φ (W k) x)‖ = 1 ∧
      ‖(Real.exp (-C (1,k)):ℂ)*φ₀ j (d529 P k b ι φ (W k) x)‖ = 1 ∧
      ‖block341 (z none) (map337 (φ₀ j) (inner529 P k b ι φ (W k) H n x))‖ < 1) ∧
    (𝔼 j : cycle466 m N, 𝔼 x, ((B:ℝ) *
      (∑ k, value529 P k b ι φ (W k) H n x τ z w j) / 2 + a)) ≤
      (B:ℝ)*((1+ε)*(∑ k, mean468 A[k] τ ι (W k)) + Fintype.card I * δ) + a := by
  have hh (k : I) (x : P.Assign b) :=
    actual529 P k b ι φ (W k) H n x τ z w hw hv (hp k) (hd k) (hr k) (h k) (hW k)
      (shell522 P k b C R T α M z hz) (hg k (project521 P k b x))
  exact ⟨fun x j k => (hh k x).1 j,combine527 (m:=m) P b τ ι W
    (fun k j x => value529 P k b ι φ (W k) H n x τ z w j) B ε δ a (fun k x => (hh k x).2)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.batch530
