import V19TargetSlot

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets

variable {p : Nat.Primes} {S : Type} [CommRing S] (F : Fontaine p) (φ : F.A →+* S)

theorem transport_refined {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module S M] [Module S N] (e : M ≃ₗ[S] N) {r : ℝ} (h : RRefined F φ M r) :
    RRefined F φ N r := by
  let _ : Module F.A M := Module.compHom M φ
  let _ : Module F.A N := Module.compHom N φ
  let e' : M ≃ₗ[F.A] N :=
    { toEquiv := e.toEquiv, map_add' := map_add e, map_smul' := fun a x => map_smul e (φ a) x }
  exact refined_equiv F e' h

variable {ι : Type} (S : Type) [CommRing S] (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module S (M i)]

/-- Coordinates outside the given set are zero. -/
def partialTarget (B : Finset ι) : Submodule S (∀ i, M i) where
  carrier := {x | ∀ i, i ∉ B → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx _ hi,hy _ hi,add_zero]
  smul_mem' := by
    intro a x hx i hi
    rw [Pi.smul_apply,hx _ hi,smul_zero]

variable {S} (ψ : F.A →+* S)

/-- Splice a refinement for each occurrence separately. -/
theorem partial_refined (r : ι → ℝ) (h : ∀ i, RRefined F ψ (M i) (r i)) (B : Finset ι) :
    RRefined F ψ (partialTarget S M B) (∑ i ∈ B, r i) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    let : Subsingleton (partialTarget S M ∅) :=
      ⟨fun x y => Subtype.ext (funext fun i =>
        (x.property i (by simp)).trans (y.property i (by simp)).symm)⟩
    rw [Finset.sum_empty]
    exact trivial_refinement _ _ _
  | @insert i B hi ih =>
    let U := partialTarget S M B
    let V := partialTarget S M (insert i B)
    have inc : U ≤ V := fun _ hx j hj => hx j (fun h => hj (Finset.mem_insert_of_mem h))
    let f := Submodule.inclusion inc
    let g := (LinearMap.proj (R := S) (φ := M) i).comp V.subtype
    have hk : LinearMap.range f = LinearMap.ker g := by
      ext x
      rw [LinearMap.mem_ker]
      change _ ↔ x.val i = 0
      constructor
      · rintro ⟨y,rfl⟩
        exact y.property i hi
      · intro hx
        have hu : x.val ∈ U := by
          intro j hj
          by_cases he : j = i
          · exact he ▸ hx
          exact x.property j (by simp [he,hj])
        exact ⟨⟨x.val,hu⟩,rfl⟩
    have hg : Function.Surjective g := by
      intro x
      have hv : Pi.single i x ∈ V := by
        intro j hj
        have hji : j ≠ i := by intro e; subst j; simp at hj
        exact Pi.single_eq_of_ne hji _
      exact ⟨⟨Pi.single i x,hv⟩, Pi.single_eq_same i x⟩
    rw [Finset.sum_insert hi,add_comm]
    exact rrefined_exact F ψ f g (Submodule.inclusion_injective inc) hk hg ih (h i)

theorem pi_refined [Fintype ι] (r : ι → ℝ) (h : ∀ i, RRefined F ψ (M i) (r i)) :
    RRefined F ψ (∀ i, M i) (∑ i, r i) := by
  have he : Function.Bijective (partialTarget S M Finset.univ).subtype :=
    ⟨Submodule.subtype_injective _,fun x => ⟨⟨x,fun i hi => False.elim (hi (Finset.mem_univ i))⟩,rfl⟩⟩
  exact transport_refined F ψ (LinearEquiv.ofBijective _ he)
    (partial_refined F M ψ r h Finset.univ)

end
end Erdos366.FiniteImage
