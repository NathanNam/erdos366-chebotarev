import SK464End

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
variable [NumberField K] [IsGalois ℚ K] (φ : K →+* ℂ)
local notation "L₀" => packet444 P b (mirror446 ι φ) W
local notation "D₀" => (MvPolynomial.X (Sum.inl none) : V₀)
local notation "Path₀" => Fin N → Fin (2*(m+1))
set_option maxHeartbeats 3900000
set_option maxRecDepth 32000

theorem local528 (n : ℕ) (x : P.Assign b)
    (hw : w^(2*(m+1)) = 1)
    (hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    (hr : r < 1) (h : sizes458 τ W R T r) (hW : reality459 τ W)
    (hz : shell455 P b z α M C R T)
    {ε δ : ℝ} (hg : good450 m n (z none) (τ w) ε δ
      (tail455 P b τ z x 0 W.r) (tail455 P b τ z x 1 W.s)
      (List.ofFn (rows458 P b τ z ι W hr h hz x))) :
    let U := L₀ x
    let a := e₀ 0 0 * ↑(U.r 0)
    let d := e₀ 1 0 * ↑(U.s 0)
    ‖(Real.exp (-C 0):ℂ)*σ₀ a‖ = 1 ∧ ‖(Real.exp (-C 1):ℂ)*σ₀ d‖ = 1 ∧
    ‖block341 (z none) (map337 σ₀ (inner460 P b ι H n x U))‖ < 1 := by
  let U := L₀ x
  let χ := phase452 P b w i k p
  have hχ := torsion452 P b w i k p hw
  have inside := inside461 P b τ z ι W w i k p H φ n x hw hv hp hd hr h hW hz hg
  have hr' (j) : R 0 j = ‖σ₀ (U.r j)‖ := by
    change R 0 j = ‖σ₀ (MvPolynomial.C (W.r j : F))‖
    rw [ev331,MvPolynomial.eval₂Hom_C,h.left]
  have hs' (j) : R 1 j = ‖σ₀ (U.s j)‖ := by
    change R 1 j = ‖σ₀ (MvPolynomial.C (W.s j : F))‖
    rw [ev331,MvPolynomial.eval₂Hom_C,h.right]
  have ht' (j) : T j = ‖σ₀ (U.t j)‖ := by
    change T j = ‖σ₀ (MvPolynomial.C (W.t j : F))‖
    rw [ev331,MvPolynomial.eval₂Hom_C,h.pulse]
  have hD : σ₀ D₀ = z none := (dummy455 P b τ z hz χ).1
  rw [hD] at inside
  have hN := normalize384 P b α χ hχ τ z M C R T hz
  exact ⟨(hN 0 U.r U.t hr' ht').1,(hN 1 U.s U.t hs' ht').1,inside⟩

theorem mean528 (n : ℕ) (x : P.Assign b)
    (hw : w^(2*(m+1)) = 1)
    (hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    (hr : r < 1) (h : sizes458 τ W R T r) (hW : reality459 τ W)
    (hz : shell455 P b z α M C R T)
    {ε δ : ℝ} (hg : good450 m n (z none) (τ w) ε δ
      (tail455 P b τ z x 0 W.r) (tail455 P b τ z x 1 W.s)
      (List.ofFn (rows458 P b τ z ι W hr h hz x))) :
    (𝔼 i, 𝔼 k, 𝔼 p : Path₀, value338 (z none)
      (map337 (ev331 U₀ τ (spin453 P b w i k p τ z)) (inner460 P b ι H n x (L₀ x)))) / 2 ≤
      (1+ε) * bound464 P b τ ι W x + δ := by
  have hm := average461 (m:=m) P b τ z ι W w H φ n x hw hv hp hd hr h hW hz
  dsimp only at hm
  have hc := hg.1
  rw [total464 P b τ z ι W x hr h hz] at hc
  rw [hm]
  exact hc.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.local528
#print axioms Erdos366.Skeleton.Neutral.mean528
