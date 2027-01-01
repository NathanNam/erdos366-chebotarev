import SK252Core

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


open PowerPrice Finset
open scoped Matrix.Norms.L2Operator BigOperators
variable {K X J : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K

omit [Fintype X] [Nonempty X] in
theorem descend252 {T r : ℝ} (F : IntermediateField K Ω)
    (R : Rig F (P.Assign r) P.Term)
    (he : ∀ i k x, F.val.toRingHom (R.coeff i k x) =
      (P.rig (algebraMap K Ω) 1 T true r).coeff i k x)
    (C : Fin 2 → ℝ) (τ : Ω →+* ℂ) (z : Option ν[r] → ℂ) (x : P.Assign r) (i : Fin 2) :
    vector252 R C (τ.comp F.val.toRingHom) z x i =
      wire244 P τ r i (amp252 C z i) x := by
  funext k
  rw [vector252,RingHom.comp_apply,he]
  rfl

/-- The compensating shift can be chosen for every prescribed collection
of positive squared amplitudes, after the sensor scaling is fixed. -/
def compensate252 (C : Fin 2 → ℝ) (target : ∀ i, P.Term i → ℝ) (i : Fin 2) (k : P.Term i) : ℝ :=
  target i k / Real.exp (-C i)^2

omit [Fintype X] [Nonempty X] [Fintype J] [NumberField K] in
theorem amplitudes252 (r α M : ℝ) (C : Fin 2 → ℝ) (target : ∀ i, P.Term i → ℝ)
    (ht : ∀ i k, 0 < target i k) (z : Option ν[r] → ℂ)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M)
      (fun l => shiftVar244 P r (compensate252 P C target) l - r * sensorF210 P r α l))) :
    ∀ i k, ‖amp252 C z i k‖^2 = target i k := by
  have hp : ∀ i k, 0 < compensate252 P C target i k :=
    fun i k => div_pos (ht i k) (pow_pos (Real.exp_pos _) _)
  intro i k
  have h := (radii244 P r α M _ hp z hz).1 i k
  rw [amp252,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold sig at h
  rw [h,compensate252,mul_div_cancel₀ _ (pow_pos (Real.exp_pos _) _).ne']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.descend252
#print axioms Erdos366.Skeleton.Neutral.compensate252
#print axioms Erdos366.Skeleton.Neutral.amplitudes252
