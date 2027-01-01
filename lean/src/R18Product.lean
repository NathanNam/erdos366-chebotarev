import P18Source

/-! Transport of the actual image suffices to split the cokernel.
The diagonal quotients have refined filtrations. The middle one is
constructed from them, without requiring a filtration as input. -/
namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.SymStep Erdos366.Jets Erdos366.Layer

section
variable {S X Y Z : Type} [CommRing S] [AddCommGroup X] [Module S X]
    [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]

def quotient_product (U : Submodule S X) (V : Submodule S Y) (W : Submodule S Z)
    (e : Z ≃ₗ[S] X × Y) (he : ∀ z, z ∈ W ↔ (e z).1 ∈ U ∧ (e z).2 ∈ V) :
    (Z ⧸ W) ≃ₗ[S] ((X ⧸ U) × (Y ⧸ V)) := by
  let f := (U.mkQ.prodMap V.mkQ).comp e.toLinearMap
  have hk : W = LinearMap.ker f := by
    ext z
    rw [he, LinearMap.mem_ker]
    change _ ↔ (U.mkQ (e z).1, V.mkQ (e z).2) = (0,0)
    rw [Prod.mk.injEq]
    exact and_congr (Submodule.Quotient.mk_eq_zero U).symm
      (Submodule.Quotient.mk_eq_zero V).symm
  have hs : Function.Surjective f := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := U.mkQ_surjective x
    obtain ⟨b,rfl⟩ := V.mkQ_surjective y
    obtain ⟨c,hc⟩ := e.surjective (a,b)
    exact ⟨c, congrArg (U.mkQ.prodMap V.mkQ) hc⟩
  exact (Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hs)

theorem refined_product {p : Nat.Primes} (F : Fontaine p) (φ : F.A →+* S)
    (e : Z ≃ₗ[S] X × Y) {a b : ℝ} (hX : RRefined F φ X a) (hY : RRefined F φ Y b) :
    RRefined F φ Z (a+b) := by
  let i := e.symm.toLinearMap.comp (LinearMap.inl S X Y)
  let j := (LinearMap.snd S X Y).comp e.toLinearMap
  have h : LinearMap.range i = LinearMap.ker j := by
    ext z
    rw [LinearMap.mem_ker]
    change (∃ x, e.symm (x,0) = z) ↔ (e z).2 = 0
    constructor
    · rintro ⟨x,rfl⟩
      rw [e.apply_symm_apply]
    · intro hz
      exact ⟨(e z).1, e.symm_apply_eq.mpr (Prod.ext rfl hz.symm)⟩
  refine rrefined_exact F φ i j (fun _ _ hz => congrArg Prod.fst (e.symm.injective hz))
    h ?_ hX hY
  intro y
  obtain ⟨z,hz⟩ := e.surjective (0,y)
  exact ⟨z,congrArg Prod.snd hz⟩

end

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι κ η : Type} {m n h : ℕ}

theorem add_colength (τ : ι → Layer.Slot p E) (σ : κ → Layer.Slot p E)
    (ρ : η → Layer.Slot p E) (q : ι → ℕ) (r : κ → ℕ) (k : η → ℕ)
    (L : Col ((prism p).R E) m →ₗ[((prism p).R E)] (ι → ((prism p).R E))) (M : Col ((prism p).R E) n →ₗ[((prism p).R E)] (κ → ((prism p).R E))) (N : Col ((prism p).R E) h →ₗ[((prism p).R E)] (η → ((prism p).R E)))
    (e : Target (parameter ρ) k ≃ₗ[((prism p).R E)] (Target (parameter τ) q × Target (parameter σ) r))
    (he : ∀ z, z ∈ LinearMap.range (requests (parameter ρ) N k) ↔
      (e z).1 ∈ LinearMap.range (requests (parameter τ) L q) ∧
      (e z).2 ∈ LinearMap.range (requests (parameter σ) M r))
    (hL : filtered τ L q (mass τ L q)) (hM : filtered σ M r (mass σ M r)) :
    colength ρ N k = colength τ L q + colength σ M r := by
  have hf : filtered ρ N k (mass τ L q + mass σ M r) :=
    refined_product (prism p) (algebraMap (prism p).A ((prism p).R E))
      (quotient_product _ _ _ e he) hL hM
  unfold colength
  rw [measured _ _ _ _ hf, add_mul]

end
end Erdos366.Split
