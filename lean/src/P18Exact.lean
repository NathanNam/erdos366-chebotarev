import P18ExactIso

/-! Spectral 6.18(a), lines 7750–7770. The kernel of the actual
forgetful map is the valuation-ring quotient by the pivot, with the
linear structure induced by evaluation. -/
namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet
variable {S A ι : Type} [CommRing S] [CommRing A] {m : ℕ} [DecidableEq ι]

theorem exact_layer (ξ : ι → S) (θ : ι → S →+* A)
    (reg : ∀ i, IsRegular (ξ i)) (ker : ∀ i x, θ i x = 0 ↔ ξ i ∣ x)
    (surj : ∀ i, Function.Surjective (θ i))
    (L : Col S m →ₗ[S] (ι → S)) (k : ι → ℕ) (i : ι)
    (z : A) (hz : ∀ a, a ∈ readings ξ θ L k i ↔ z ∣ a) :
    Function.Surjective (discard ξ L k i) ∧
    (letI : Module S (A ⧸ Ideal.span ({z} : Set A)) :=
       Module.compHom (A ⧸ Ideal.span ({z} : Set A)) (θ i)
     Nonempty ((A ⧸ Ideal.span ({z} : Set A)) ≃ₗ[S] LinearMap.ker (discard ξ L k i))) := by
  obtain ⟨e⟩ := residue_layer (ξ i) (θ i) (ker i) (surj i)
    (LinearMap.range (new_pivot ξ reg L k i)) z
    (fun x => (pivot_readings ξ θ reg ker L k i x).trans (hz (θ i x)))
  exact ⟨discard_surjective ξ L k i,⟨e.trans (OneLayer.layerEquiv
    (requests ξ L (bump k i)) (dropAt ξ k i) (atLayer (x := ξ) k i (reg i).left))⟩⟩

theorem exact_sequence (ξ : ι → S) (θ : ι → S →+* A)
    (reg : ∀ i, IsRegular (ξ i)) (ker : ∀ i x, θ i x = 0 ↔ ξ i ∣ x)
    (surj : ∀ i, Function.Surjective (θ i))
    (L : Col S m →ₗ[S] (ι → S)) (k : ι → ℕ) (i : ι)
    (z : A) (hz : ∀ a, a ∈ readings ξ θ L k i ↔ z ∣ a) :
    letI : Module S (A ⧸ Ideal.span ({z} : Set A)) :=
      Module.compHom (A ⧸ Ideal.span ({z} : Set A)) (θ i)
    ∃ j : (A ⧸ Ideal.span ({z} : Set A)) →ₗ[S] Coker ξ L (bump k i),
      Function.Injective j ∧ LinearMap.range j = LinearMap.ker (discard ξ L k i) ∧
      Function.Surjective (discard ξ L k i) := by
  let _ : Module S (A ⧸ Ideal.span ({z} : Set A)) :=
    Module.compHom (A ⧸ Ideal.span ({z} : Set A)) (θ i)
  obtain ⟨h,⟨e⟩⟩ := exact_layer ξ θ reg ker surj L k i z hz
  refine ⟨(LinearMap.ker (discard ξ L k i)).subtype.comp e.toLinearMap,
    Subtype.val_injective.comp e.injective,?_,h⟩
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact (e x).property
  · intro y hy
    refine ⟨e.symm ⟨y,hy⟩,?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)

end
end Erdos366.Layer
