import SK458End
import SK457End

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

structure reality459 (τ : F →+* ℂ) (W : Frame442 F N) : Prop where
  center : ∀ j, τ (W.C j) = star (τ (W.c j))
  weight : ∀ j, τ (W.t j) = (Real.sqrt (1-‖τ (W.c j)‖^2) : ℂ)
  left : ∀ j, conj (τ (ratio442 W.r W.t j)) = τ (ratio442 W.r W.t j)
  right : ∀ j, conj (τ (ratio442 W.s W.t j)) = τ (ratio442 W.s W.t j)

theorem last459 (s : Fin 2) (u : Fin (N+1) → Fˣ)
    (x : P.Assign b) (hs : ∀ c : P.Piece s, c = P.core s) (hd : (P.win s).d = 1) :
    σ₀ (normal381 (Units.map MvPolynomial.C.toMonoidHom (u (Fin.last N))) 1
      (l₀ x s (Fin.last N))) = tail455 P b τ z x s u := by
  rw [normal381,mul_one,map_mul,terminal453 P b w i k p ι τ z H s x hs hd]
  change ev331 U₀ τ Z₀ (MvPolynomial.C (↑(u (Fin.last N))⁻¹ : F)) * _ = _
  rw [ev331,MvPolynomial.eval₂Hom_C]
  rfl

variable [NumberField K] [IsGalois ℚ K] (φ : K →+* ℂ)

theorem slot459 (x : P.Assign b) (j : Fin N) (hw : w^(2*(m+1)) = 1)
    (hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J) (hd : ∀ s, (P.win s).d = 1)
    (hr : r < 1) (h : sizes458 τ W R T r) (hW : reality459 τ W)
    (hz : shell455 P b z α M C R T) :
    let U := packet444 P b (mirror446 ι φ) W x
    let d := link296 i k (rows458 P b τ z ι W hr h hz x j)
    σ₀ (U.c j) = d.c ∧ σ₀ (U.C j) = star d.c ∧
    σ₀ (U.t j) = (Real.sqrt (1-‖d.c‖^2):ℂ) ∧
    σ₀ (normal381 (U.r j.castSucc) (U.t j) (l₀ x 0 j.castSucc)) = d.h ∧
    σ₀ (normal381 (U.s j.castSucc) (U.t j) (l₀ x 1 j.castSucc)) = d.k ∧
    σ₀ (U.H j) = star d.h ∧ σ₀ (U.B j) = star d.k ∧
    σ₀ (normal381 (U.r j.castSucc) (U.t j) (e₀ 0 j.succ * ↑(U.r j.succ))) = (τ w)^(p j).val * d.a ∧
    σ₀ (normal381 (U.s j.castSucc) (U.t j) (e₀ 1 j.succ * ↑(U.s j.succ))) = (τ w)^(p j).val * d.b := by
  intro U d
  have hs := paired457 P hp
  have hz' : shell455 P b Z₀ α M C R T :=
    rotate455 P b τ z hz (torsion452 P b w i k p hw)
  have hh := both447 P b ι τ Z₀ H φ W j x hv hs hd
    (fun s => noise455 P b Z₀ hz' s j.castSucc (P.core s)) (hW.left j) (hW.right j)
  have ha : σ₀ (normal381 (U.r j.castSucc) (U.t j) (l₀ x 0 j.castSucc)) = d.h := by
    dsimp only [U,packet444,build442]
    rw [scale447]
    exact signal453 P b w i k p ι τ z H 0 j x (hs 0) (hd 0) (τ (ratio442 W.r W.t j))
  have hb : σ₀ (normal381 (U.s j.castSucc) (U.t j) (l₀ x 1 j.castSucc)) = d.k := by
    dsimp only [U,packet444,build442]
    rw [scale447]
    exact signal453 P b w i k p ι τ z H 1 j x (hs 1) (hd 1) (τ (ratio442 W.s W.t j))
  have hconst (v : F) : σ₀ (MvPolynomial.C v) = τ v := by rw [ev331,MvPolynomial.eval₂Hom_C]
  refine ⟨hconst _, (hconst _).trans (hW.center j), (hconst _).trans (hW.weight j),ha,hb,?_,?_,
    rotated454 P b w i k p τ z 0 W.r W.t j,rotated454 P b w i k p τ z 1 W.s W.t j⟩
  · rw [← ha]
    exact hh.1
  · rw [← hb]
    exact hh.2


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reality459
#print axioms Erdos366.Skeleton.Neutral.last459
#print axioms Erdos366.Skeleton.Neutral.slot459
