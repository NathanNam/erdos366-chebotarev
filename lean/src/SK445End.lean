import SK443End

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
variable [Fintype J]
  (ι : K →+* F) (τ : F →+* ℂ)
  (z : Option (Var (P.Assign b) P.Term) → ℂ)

theorem live445 (H : ℝ) (i : Fin 2) (j : Fin N) (x : P.Assign b)
    (hs : ∀ c : P.Piece i, c = P.core i) (hd : (P.win i).d = 1) :
    ev331 U₀ τ z (local333 P b (P.rig ι 1 H true b)
      (ins331 U₀) x i j.castSucc) =
    τ (ι ((slot430 P b i j x).1 : K)) +
      z (some (.inl ⟨i,j.castSucc,some (P.core i)⟩)) * τ (Seed.value F (slot430 P b i j x).2) := by
  rw [local333, Finset.sum_eq_single (P.core i) (fun c _ hc => (hc (hs c)).elim) (by simp)]
  rw [map_add, map_mul, insert331, insert331,insert331,MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', Function.comp_apply, MvPolynomial.eval₂Hom_C]
  simp [WindowPrice.Mux.rig,WindowPrice.Mux.coefficient,WindowPrice.Mux.carrier,slot430,hd]

theorem star445 (H : ℝ) (i : Fin 2) (j : Fin N) (x : P.Assign b)
    (hs : ∀ c : P.Piece i, c = P.core i) (hd : (P.win i).d = 1)
    (ha : ∀ k, τ (a k) = conj (τ (ι k)))
    (hz : ‖z (some (.inl ⟨i,j.castSucc,some (P.core i)⟩))‖ = 1) :
    ev331 U₀ τ z (MvPolynomial.rename (corner400 U₀) (dual443 P b a i j (slot430 P b i j x))) =
      conj (ev331 U₀ τ z (local333 P b (P.rig ι 1 H true b) (ins331 U₀) x i j.castSucc)) := by
  rw [evaluate443,live445 P b ι τ z H i j x hs hd, map_add,map_mul, ha,
    Complex.inv_eq_conj (Seed.norm_embedding_value F τ _),Complex.inv_eq_conj hz,mul_comm]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.live445
#print axioms Erdos366.Skeleton.Neutral.star445
