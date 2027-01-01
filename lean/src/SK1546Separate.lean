import SK1537End
import SK267Sharp
import CG77Through
import AV76Warm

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


open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.QuotientTerm Erdos366.MixedGate Erdos366.TapPrice
open Erdos366.RawPacket Erdos366.RemovalGate
open WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open scoped BigOperators NumberField
set_option maxHeartbeats 5400000
set_option maxRecDepth 17500

omit [IsGalois ℚ E]

theorem separate1546 {R Y K : Type} [CommRing R] [Finite K] [Finite Y]
    (f : (K → ℤ) ≃+ R) (out : Y → R) :
    ∃ (F : Type) (_ : CommRing F) (_ : Finite F) (φ : R →+* F),
      ∀ x y, φ (out x) = φ (out y) → out x = out y := by
  obtain ⟨N,hN,hsep⟩ := Erdos366.Literal.finite_table (fun y => f.symm (out y))
  let : NeZero N := ⟨by omega⟩
  let J := Ideal.span ({(N : R)} : Set R)
  let φ := Ideal.Quotient.mk J
  let c : R → K → ZMod N := fun x i => f.symm x i
  have exact₀ (x y : R) : φ x = φ y ↔ c x = c y := by
    rw [← sub_eq_zero,← map_sub]
    change Ideal.Quotient.mk J (x-y) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,show J = Ideal.span ({(N:R)} : Set R) from rfl,
      Ideal.mem_span_singleton]
    have coord (i : K) : c x i = c y i ↔ (N:ℤ) ∣ f.symm (x-y) i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,map_sub,Pi.sub_apply,Int.cast_sub,sub_eq_zero]
    rw [funext_iff]
    simp only [coord]
    constructor
    · rintro ⟨z,hz⟩ i
      rw [hz,← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
      exact dvd_mul_right _ _
    · intro h
      choose v hv using h
      refine ⟨f v,f.symm.injective ?_⟩
      rw [← nsmul_eq_mul,map_nsmul,AddEquiv.symm_apply_apply]
      funext i
      rw [Pi.smul_apply,nsmul_eq_mul,hv]
  have onto : Function.Surjective φ := Ideal.Quotient.mk_surjective
  choose s hs using onto
  have inj : Function.Injective (c ∘ s) := by
    intro x y e
    simpa only [hs] using (exact₀ (s x) (s y)).mpr e
  exact ⟨R ⧸ J, inferInstance, Finite.of_injective _ inj, φ,
    fun x y h => f.symm.injective (hsep x y (congrFun ((exact₀ _ _).mp h)))⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.separate1546
