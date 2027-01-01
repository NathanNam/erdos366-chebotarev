import SK447End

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

theorem norm456 (r : Fin (N+1) → Fˣ) (t : Fin N → Fˣ) (j : Fin N) :
    ‖τ (ratio442 r t j)‖ = (‖τ (r j.castSucc)‖ * ‖τ (t j)‖)⁻¹ := by
  rw [ratio442,Units.val_inv_eq_inv_val,Units.val_mul,map_inv₀,map_mul,norm_inv,norm_mul]

variable [NumberField K] [Finite X]

theorem envelope456 (R : Fin 2 → Fin (N+1) → ℝ) (T : Fin N → ℝ) :
    ∃ L : ℝ, 0 < L ∧
      (∀ (i : Fin 2) (x : X) (σ : K →+* ℂ), ‖σ ((P.win i).x x)‖ ≤ L) ∧
      (∀ (i : Fin 2) (j : Fin N), (R i j.castSucc * T j)⁻¹ ≤ L) ∧
      ∀ i, (R i (Fin.last N))⁻¹ ≤ L := by
  let f (t : Fin 2 × X × (K →ₐ[ℚ] ℂ)) := ‖t.2.2 ((P.win t.1).x t.2.1)‖
  let g (t : Fin 2 × Fin N) := (R t.1 t.2.castSucc * T t.2)⁻¹
  let h (i : Fin 2) := (R i (Fin.last N))⁻¹
  obtain ⟨u,hu⟩ := (Set.finite_range f).bddAbove
  obtain ⟨v,hv⟩ := (Set.finite_range g).bddAbove
  obtain ⟨w,hw⟩ := (Set.finite_range h).bddAbove
  let L := max (max 1 u) (max v w)
  have hp : 1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨L,lt_of_lt_of_le zero_lt_one hp,?_,?_,?_⟩
  · intro i x σ
    exact (hu (Set.mem_range_self (f:=f) (i,x,σ.toRatAlgHom))).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · intro i j
    exact (hv (Set.mem_range_self (f:=g) (i,j))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · intro i
    exact (hw (Set.mem_range_self (f:=h) i)).trans
      ((le_max_right _ _).trans (le_max_right _ _))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.norm456
#print axioms Erdos366.Skeleton.Neutral.envelope456
