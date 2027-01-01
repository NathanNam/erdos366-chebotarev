import SK459End
import SK449End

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

variable [NumberField K] [IsGalois ℚ K] (φ : K →+* ℂ)
set_option maxHeartbeats 28000000

def inner460 (n : ℕ) (x : P.Assign b) (U : Data382 V₀ N) : Raw337 V₀ :=
  seq381 n (MvPolynomial.X (Sum.inl none)) U.c U.C U.H U.B
    (l₀ x 0) (l₀ x 1) (e₀ 0) (e₀ 1) U.r U.s U.t 0

theorem list460 (g : Fin N → Row296) (j : Fin N) :
    ((List.ofFn g).map (link296 i k)).get
      (Fin.cast (show N = ((List.ofFn g).map (link296 i k)).length by simp) j) =
        link296 i k (g j) := by
  simp

theorem matched460 (n : ℕ) (x : P.Assign b) (hw : w^(2*(m+1)) = 1)
    (hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    (hr : r < 1) (h : sizes458 τ W R T r) (hW : reality459 τ W)
    (hz : shell455 P b z α M C R T) :
    let U := packet444 P b (mirror446 ι φ) W x
    let ds := List.ofFn (rows458 P b τ z ι W hr h hz x)
    let s := tail296 (tail455 P b τ z x 0 W.r) (tail455 P b τ z x 1 W.s)
    let hl : (ds.map (link296 i k)).length = N := by simp [ds]
    map337 σ₀ (inner460 P b ι H n x U) =
      run337 (m:=m) n (z none) (τ w) s (ds.map (link296 i k)) (fun j => p (Fin.cast hl j)) := by
  intro U ds s hl
  have hD : σ₀ (MvPolynomial.X (Sum.inl none)) = z none :=
    (dummy455 P b τ z hz (phase452 P b w i k p)).1
  have hs := paired457 P hp
  have h0 := last459 P b τ z ι w i k p H 0 W.r x (hs 0) (hd 0)
  have h1 := last459 P b τ z ι w i k p H 1 W.s x (hs 1) (hd 1)
  have hm := chain449 (m:=m) σ₀ n (MvPolynomial.X (Sum.inl none)) (τ w) U (l₀ x 0) (l₀ x 1)
    (e₀ 0) (e₀ 1) p (ds.map (link296 i k)) hl _ _ h0 h1
  rw [hD] at hm
  apply hm
  intro j
  dsimp only [ds]
  rw [list460]
  exact slot459 P b τ z ι W w i k p H φ x j hw hv hp hd hr h hW hz


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inner460
#print axioms Erdos366.Skeleton.Neutral.list460
#print axioms Erdos366.Skeleton.Neutral.matched460
