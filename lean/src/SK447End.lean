import SK444End
import SK445End
import SK446End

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
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
    (a : K →+* F)
local notation "U₀" => noise298 P b
local notation "U₁" => unitSet302 U₀
local notation "V₀" => aux342 P b F
local notation "Q₀" => MvPolynomial (↥U₁ ⊕ ↥U₁) F
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000

open scoped ComplexConjugate
variable [NumberField K] [IsGalois ℚ K] [Fintype J]
  (ι : K →+* F) (τ : F →+* ℂ)
  (z : Option (Var (P.Assign b) P.Term) → ℂ)

omit [NumberField K] [IsGalois ℚ K] [Fintype J] [CharZero F] [IsAlgClosed F] in
theorem scale447 (r : Fin (N+1) → Fˣ) (t : Fin N → Fˣ) (j : Fin N) (y : V₀) :
    ev331 U₀ τ z (normal381 (Units.map MvPolynomial.C.toMonoidHom (r j.castSucc))
      (Units.map MvPolynomial.C.toMonoidHom (t j)) y) =
    τ (ratio442 r t j) * ev331 U₀ τ z y := by
  rw [normal381, ← map_mul, ← map_inv, map_mul]
  change ev331 U₀ τ z (MvPolynomial.C (ratio442 r t j)) * _ = _
  rw [ev331,MvPolynomial.eval₂Hom_C]

theorem both447 (H : ℝ) (φ : K →+* ℂ) (W : Frame442 F N) (j : Fin N) (x : P.Assign b)
    (hv : InfinitePlace.mk φ = InfinitePlace.mk (τ.comp ι))
    (hs : ∀ i, ∀ c : P.Piece i, c = P.core i) (hd : ∀ i, (P.win i).d = 1)
    (hz : ∀ i, ‖z (some (.inl ⟨i,j.castSucc,some (P.core i)⟩))‖ = 1)
    (hr : conj (τ (ratio442 W.r W.t j)) = τ (ratio442 W.r W.t j))
    (ht : conj (τ (ratio442 W.s W.t j)) = τ (ratio442 W.s W.t j)) :
    let U := packet444 P b (mirror446 ι φ) W x
    let f := ev331 U₀ τ z
    let l := fun i => local333 P b (P.rig ι 1 H true b) (ins331 U₀) x i j.castSucc
    f (U.H j) = conj (f (normal381 (U.r j.castSucc) (U.t j) (l 0))) ∧
    f (U.B j) = conj (f (normal381 (U.s j.castSucc) (U.t j) (l 1))) := by
  have h := star445 P b (mirror446 ι φ) ι τ z H
  dsimp only [packet444, build442]
  constructor
  · rw [scale447, map_mul, map_mul, hr, h 0 j x (hs 0) (hd 0) (place446 ι φ τ hv) (hz 0)]
    rw [ev331,MvPolynomial.eval₂Hom_C]
  · rw [scale447, map_mul, map_mul, ht, h 1 j x (hs 1) (hd 1) (place446 ι φ τ hv) (hz 1)]
    rw [ev331,MvPolynomial.eval₂Hom_C]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scale447
#print axioms Erdos366.Skeleton.Neutral.both447
