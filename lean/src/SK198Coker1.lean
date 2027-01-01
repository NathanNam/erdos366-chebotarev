import SK182Residual
import SK172ContactKernel
import JetInterpolation
import R18Signed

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)



open Global366.Jet Erdos366.Layer OAI.NumberTheory.Beal.Jets

section
variable {A ι : Type} [CommRing A] {m : ℕ}

/-- Pull the cokernel quotient back to the original unrestricted row values. -/
def present198 (ξ : ι → A) (f : Col A m →ₗ[A] (ι → A)) (k : ι → ℕ) :
    (ι → A) →ₗ[A] Coker ξ f k :=
  (LinearMap.range (requests ξ f k)).mkQ.comp (reduceAt ξ k)

theorem presentSurj198 (ξ : ι → A) (f : Col A m →ₗ[A] (ι → A)) (k : ι → ℕ) :
    Function.Surjective (present198 ξ f k) :=
  (LinearMap.range (requests ξ f k)).mkQ_surjective.comp (reduce_surj ξ k)

theorem presentZero198 (ξ : ι → A) (f : Col A m →ₗ[A] (ι → A)) (k : ι → ℕ)
    (y : ι → A) :
    y ∈ LinearMap.ker (present198 ξ f k) ↔ ∃ v, ∀ i, ξ i ^ k i ∣ f v i - y i := by
  rw [LinearMap.mem_ker, present198, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  refine exists_congr fun v => ?_
  rw [requests, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, reduce_zero_iff]
  rfl

/-- Replacing generators by associates in each slot preserves the cokernel.
No equality of the chosen generators themselves is required. -/
def coker198 (ξ η : ι → A) (f : Col A m →ₗ[A] (ι → A)) (k : ι → ℕ)
    (he : ∀ i x, ξ i ∣ x ↔ η i ∣ x) : Coker ξ f k ≃ₗ[A] Coker η f k := by
  have hk : LinearMap.ker (present198 ξ f k) = LinearMap.ker (present198 η f k) := by
    ext y
    rw [presentZero198,presentZero198]
    refine exists_congr fun v => forall_congr' fun i => ?_
    exact ⟨fun h => (pow_dvd_pow_of_dvd ((he i _).mp dvd_rfl) _).trans h,
      fun h => (pow_dvd_pow_of_dvd ((he i _).mpr dvd_rfl) _).trans h⟩
  exact (((present198 ξ f k).quotKerEquivOfSurjective (presentSurj198 ξ f k)).symm.trans
    (Submodule.quotEquivOfEq _ _ hk)).trans
    ((present198 η f k).quotKerEquivOfSurjective (presentSurj198 η f k))

variable {p : Nat.Primes} {F : Fontaine p}

theorem refinedTransport198 (up : F.A →+* A) {M N : Type}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) {r : ℝ} (h : RRefined F up M r) : RRefined F up N r := by
  let _ : Module F.A M := Module.compHom _ up
  let _ : Module F.A N := Module.compHom _ up
  let f : M ≃ₗ[F.A] N := {
    toEquiv := e.toEquiv
    map_add' := map_add e
    map_smul' := fun a x => e.map_smul (up a) x }
  exact refined_equiv F f h

end

variable {p : Nat.Primes} {ι : Type} [Fintype ι] {m : ℕ}

/-- The only unit conversion still outstanding is the final multiplication
of the normalized mass by log p in the definition of colength. -/
theorem tableMass198 (B : Table (prism p) ((prism p).R E) ι m)
    (τ : ι → Erdos366.Layer.Slot p E) (k : ι → ℕ)
    (hup : B.up = algebraMap (prism p).A ((prism p).R E))
    (hξ : ∀ i x, (B.pt i).ξ ∣ x ↔ parameter τ i ∣ x)
    {r : ℝ} (hv : B.HasVolume k r) :
    mass τ B.eval k = r + B.denCost k := by
  have h : RRefined (prism p) B.up (B.Q k) (r + B.denCost k) := by
    let _ : Module (prism p).A (B.Q k) := Module.compHom _ B.up
    exact (refined_iff_concrete (prism p) (M := B.Q k)).mpr hv
  rw [hup] at h
  apply measured
  exact refinedTransport198 (F := prism p) _ (coker198 _ _ B.eval k hξ) h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.present198
#print axioms Erdos366.Skeleton.Neutral.presentSurj198
#print axioms Erdos366.Skeleton.Neutral.presentZero198
#print axioms Erdos366.Skeleton.Neutral.coker198
#print axioms Erdos366.Skeleton.Neutral.refinedTransport198
#print axioms Erdos366.Skeleton.Neutral.tableMass198
