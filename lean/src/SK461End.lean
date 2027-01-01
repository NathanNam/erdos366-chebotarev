import SK460End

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

open scoped BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 28000000
local notation "Path₀" => Fin N → Fin (2*(m+1))

theorem reindex461 {n k : ℕ} (h : n = k) (f : (Fin k → Fin (2*(m+1))) → ℝ)
    (g : (Fin n → Fin (2*(m+1))) → ℝ)
    (eq : ∀ p, f p = g (fun j => p (Fin.cast h j))) :
    (𝔼 p, f p) = (𝔼 q, g q) := by
  subst k
  exact congrArg (fun y : (Fin n → Fin (2*(m+1))) → ℝ => 𝔼 p, y p) (funext eq)

variable [NumberField K] [IsGalois ℚ K] (φ : K →+* ℂ)

theorem average461 (n : ℕ) (x : P.Assign b) (hw : w^(2*(m+1)) = 1)
    (hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    (hr : r < 1) (h : sizes458 τ W R T r) (hW : reality459 τ W)
    (hz : shell455 P b z α M C R T) :
    let U := packet444 P b (mirror446 ι φ) W x
    let ds := List.ofFn (rows458 P b τ z ι W hr h hz x)
    let s := tail296 (tail455 P b τ z x 0 W.r) (tail455 P b τ z x 1 W.s)
    let Y := fun i k (p : Path₀) =>
      map337 (ev331 U₀ τ (spin453 P b w i k p τ z)) (inner460 P b ι H n x U)
    (𝔼 i, 𝔼 k, 𝔼 p, value338 (z none) (Y i k p)) = avg338 m n (z none) (τ w) s ds := by
  intro U ds s Y
  unfold avg338
  refine Finset.expect_congr rfl fun i _ => Finset.expect_congr rfl fun k _ => ?_
  refine reindex461 (m:=m) (show (ds.map (link296 i k)).length = N by simp [ds]) _ _ ?_
  intro p
  exact congrArg (value338 (z none))
    (matched460 P b τ z ι W w i k p H φ n x hw hv hp hd hr h hW hz)

theorem inside461 (n : ℕ) (x : P.Assign b) (hw : w^(2*(m+1)) = 1)
    (hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    (hr : r < 1) (h : sizes458 τ W R T r) (hW : reality459 τ W)
    (hz : shell455 P b z α M C R T)
    {ε δ : ℝ} (hg : good450 m n (z none) (τ w) ε δ
      (tail455 P b τ z x 0 W.r) (tail455 P b τ z x 1 W.s)
      (List.ofFn (rows458 P b τ z ι W hr h hz x))) :
    let U := packet444 P b (mirror446 ι φ) W x
    ‖block341 (σ₀ (MvPolynomial.X (Sum.inl none))) (map337 σ₀ (inner460 P b ι H n x U))‖ < 1 := by
  intro U
  have hD : σ₀ (MvPolynomial.X (Sum.inl none)) = z none :=
    (dummy455 P b τ z hz (phase452 P b w i k p)).1
  have e := matched460 P b τ z ι W w i k p H φ n x hw hv hp hd hr h hW hz
  dsimp only at e
  rw [hD, e]
  exact hg.2 i k _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reindex461
#print axioms Erdos366.Skeleton.Neutral.average461
#print axioms Erdos366.Skeleton.Neutral.inside461
