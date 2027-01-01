import SK384End
import SK445End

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

def shell455 (α M : ℝ) (C : Fin 2 → ℝ) (R : Fin 2 → Fin (N+1) → ℝ)
    (T : Fin N → ℝ) : Prop :=
  ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => shift384 P b C R T l - b*sensorF210 P b α l))

variable {α M : ℝ} {C : Fin 2 → ℝ} {R : Fin 2 → Fin (N+1) → ℝ} {T : Fin N → ℝ}
    (hz : shell455 P b z α M C R T)

include hz in
theorem rotate455 {χ : ν₀ → F} (hχ : phases209 χ) :
    shell455 P b (fun o => τ (lift209 χ o) * z o) α M C R T := by
  intro o
  obtain ⟨n,hn,h⟩ := phasesLift209 hχ o
  have he : ‖τ (lift209 χ o)‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
    rw [← norm_pow, ← map_pow,h,map_one,norm_one]
  rw [norm_mul,he,one_mul,hz o]

include hz in
theorem noise455 (s : Fin 2) (j : Fin (N+1)) (c : P.Piece s) :
    ‖z (some (.inl ⟨s,j,some c⟩))‖ = 1 := by
  rw [hz]
  change Real.exp (0-b*0) = 1
  rw [mul_zero,sub_zero,Real.exp_zero]

include hz in
theorem dummy455 (χ : ν₀ → F) :
    ev331 U₀ τ (fun o => τ (lift209 χ o) * z o) (MvPolynomial.X (Sum.inl none)) = z none ∧
    ‖z none‖ = Real.exp (-M) := by
  refine ⟨?_, hz none⟩
  rw [ev331, MvPolynomial.eval₂Hom_X']
  change τ 1 * z none = _
  rw [map_one,one_mul]

variable [CharZero F] [IsAlgClosed F]

def symbol455 (x : P.Assign b) (s : Fin 2) (j : Fin (N+1)) :=
  z (some (.inl ⟨s,j,some (P.core s)⟩)) * τ (Seed.value F (x.2 ⟨s,j,P.core s⟩))

def tail455 (x : P.Assign b) (s : Fin 2) (r : Fin (N+1) → Fˣ) : ℂ :=
  τ (↑(r (Fin.last N))⁻¹ : F) * symbol455 P b τ z x s (Fin.last N)

include hz in
theorem modulus455 (x : P.Assign b) (s : Fin 2) (j : Fin (N+1)) :
    ‖symbol455 P b τ z x s j‖ = 1 := by
  rw [symbol455,norm_mul,noise455 P b z hz,Seed.norm_embedding_value,one_mul]

include hz in
theorem last455 (x : P.Assign b) (s : Fin 2) (r : Fin (N+1) → Fˣ) :
    ‖tail455 P b τ z x s r‖ = ‖τ (r (Fin.last N))‖⁻¹ := by
  rw [tail455,norm_mul,modulus455 P b τ z hz,mul_one,Units.val_inv_eq_inv_val,map_inv₀,norm_inv]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shell455
#print axioms Erdos366.Skeleton.Neutral.rotate455
#print axioms Erdos366.Skeleton.Neutral.noise455
#print axioms Erdos366.Skeleton.Neutral.dummy455
#print axioms Erdos366.Skeleton.Neutral.symbol455
#print axioms Erdos366.Skeleton.Neutral.tail455
#print axioms Erdos366.Skeleton.Neutral.modulus455
#print axioms Erdos366.Skeleton.Neutral.last455
