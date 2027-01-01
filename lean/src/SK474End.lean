import SK465End
import SK468End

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


open scoped BigOperators ComplexConjugate
open Finset WindowPrice
variable {F : Type} [Field F] [CharZero F]
    {K X J : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
    [Fintype X] [Fintype J] (P : WindowPrice.Mux K A J (Fin 2) N)
    (q : Fin 2 → Fin (N+1) → ℚ) (u : Fin N → ℚ)
    (hq : ∀ i j, 0 < q i j) (hu : ∀ j, |u j| < 1)
    (ι : K →+* F) (τ : F →+* ℂ)
local notation "W₀" => frame465 q u F hq hu
set_option maxHeartbeats 1800000

def scale474 (i : Fin 2) (j : Fin N) : ℂ :=
  ((q i j.castSucc : ℂ) * (height465 (u j) : ℂ))⁻¹

def base474 (φ : K →+* ℂ) : ℝ :=
  𝔼 a : J → X, (((‖(q 0 (Fin.last N) : ℂ)‖⁻¹)^2 + (‖(q 1 (Fin.last N) : ℂ)‖⁻¹)^2)/2 +
    ∑ j : Fin N, entry464 (φ ((P.win 0).x (a (P.page 0 j)) : K))
      (φ ((P.win 1).x (a (P.page 1 j)) : K)) (scale474 q u 0 j)
      (scale474 q u 1 j) (tangent465 (u j) : ℂ))

omit [NumberField K] in
theorem restrict474 : mean468 P τ ι W₀ = base474 P q u (τ.comp ι) := by
  unfold mean468 base474
  refine expect_congr rfl fun a _ => ?_
  simp only [labels468,frame465,ratio442,Units.val_inv_eq_inv_val,Units.val_mul,
    unit465,Units.val_mk0,map_inv₀,map_mul,map_ratCast,scale474,RingHom.comp_apply]

theorem conjugate474 (x y : ℂ) (j : Fin N) :
    entry464 (conj x) (conj y) (scale474 q u 0 j) (scale474 q u 1 j) (tangent465 (u j) : ℂ) =
    entry464 x y (scale474 q u 0 j) (scale474 q u 1 j) (tangent465 (u j) : ℂ) := by
  have h := Complex.conj_re ((tangent465 (u j) : ℂ)*scale474 q u 0 j*scale474 q u 1 j*x*y)
  simp only [map_mul,scale474,map_inv₀,map_ratCast] at h
  simp only [entry464,scale474,Complex.norm_conj,h]

omit [NumberField K] in
theorem invariant474 (φ ψ : K →+* ℂ) (h : InfinitePlace.mk φ = InfinitePlace.mk ψ) :
    base474 P q u φ = base474 P q u ψ := by
  rcases InfinitePlace.mk_eq_iff.mp h with h|h
  · rw [h]
  · rw [← h]
    unfold base474
    simp only [ComplexEmbedding.conjugate_coe_eq,conjugate474]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scale474
#print axioms Erdos366.Skeleton.Neutral.base474
#print axioms Erdos366.Skeleton.Neutral.restrict474
#print axioms Erdos366.Skeleton.Neutral.conjugate474
#print axioms Erdos366.Skeleton.Neutral.invariant474
