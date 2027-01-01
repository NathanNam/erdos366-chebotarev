import Mathlib.LinearAlgebra.Quotient.Basic

/-! Adding a single request. The new map f is followed by a surjection π
that forgets this request. An identification e of the layer with V gives
a pivot map into V. The theorem concerns modules, before any length is
assigned. In particular it assumes no comparison or numerical estimate. -/
namespace Global366.OneLayer
open LinearMap
noncomputable section
set_option autoImplicit false

variable {R M N P V : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup V] [Module R V]
  (f : M →ₗ[R] N) (π : N →ₗ[R] P) (e : ker π ≃ₗ[R] V)

/-- The new reading on the kernel of all previous requests. -/
def pivot : ker (π.comp f) →ₗ[R] V :=
  e.toLinearMap.comp ((f.domRestrict (ker (π.comp f))).codRestrict
    (ker π) (fun x => x.property))

def enter : V →ₗ[R] N := (ker π).subtype.comp e.symm.toLinearMap

theorem pivot_image (v : V) :
    v ∈ range (pivot f π e) ↔ enter π e v ∈ range f := by
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x.val,?_⟩
    change f x.val = (e.symm (e ⟨f x.val,x.property⟩)).val
    rw [e.symm_apply_apply]
  · rintro ⟨x,hx⟩
    have h : x ∈ ker (π.comp f) := by
      change π (f x) = 0
      rw [hx]
      exact (e.symm v).property
    refine ⟨⟨x,h⟩,e.symm.injective ?_⟩
    apply Subtype.ext
    change (e.symm (e ⟨f x,h⟩)).val = (e.symm v).val
    rw [e.symm_apply_apply]
    exact hx

def addLayer : (V ⧸ range (pivot f π e)) →ₗ[R] (N ⧸ range f) :=
  (range (pivot f π e)).mapQ (range f) (enter π e)
    (fun v h => (pivot_image f π e v).mp h)

def forget : (N ⧸ range f) →ₗ[R] (P ⧸ range (π.comp f)) :=
  (range f).mapQ (range (π.comp f)) π (by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩)

theorem add_injective : Function.Injective (addLayer f π e) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro t
  obtain ⟨v,rfl⟩ := (range (pivot f π e)).mkQ_surjective t
  change Submodule.Quotient.mk (p := range f) (enter π e v) = 0 →
    Submodule.Quotient.mk (p := range (pivot f π e)) v = 0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero, pivot_image]
  exact id

theorem exact_at_new : range (addLayer f π e) = ker (forget f π) := by
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    obtain ⟨v,rfl⟩ := (range (pivot f π e)).mkQ_surjective t
    apply LinearMap.mem_ker.mpr
    change (range (π.comp f)).mkQ (π (enter π e v)) = 0
    rw [show π (enter π e v) = 0 from (e.symm v).property, map_zero]
  · intro t ht
    obtain ⟨z,rfl⟩ := (range f).mkQ_surjective t
    have h : (range (π.comp f)).mkQ (π z) = 0 := ht
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨x,hx⟩ := h
    have hz : z - f x ∈ ker π := by
      rw [mem_ker,map_sub,← show π (f x) = π z from hx,sub_self]
    let v : ker π := ⟨z - f x,hz⟩
    refine ⟨(range (pivot f π e)).mkQ (e v),?_⟩
    change (range f).mkQ (enter π e (e v)) = (range f).mkQ z
    have hv : enter π e (e v) = z - f x := by simp [enter,v]
    rw [hv,map_sub,sub_eq_self,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨x,rfl⟩

theorem forget_surjective (hπ : Function.Surjective π) :
    Function.Surjective (forget f π) := by
  intro t
  obtain ⟨y,rfl⟩ := (range (π.comp f)).mkQ_surjective t
  obtain ⟨z,rfl⟩ := hπ y
  exact ⟨(range f).mkQ z,rfl⟩

def layerEquiv : (V ⧸ range (pivot f π e)) ≃ₗ[R] ker (forget f π) :=
  (LinearEquiv.ofInjective _ (add_injective f π e)).trans
    (LinearEquiv.ofEq _ _ (exact_at_new f π e))

theorem one_layer (hπ : Function.Surjective π) :
    Function.Injective (addLayer f π e) ∧
    range (addLayer f π e) = ker (forget f π) ∧
    Function.Surjective (forget f π) :=
  ⟨add_injective f π e,exact_at_new f π e,forget_surjective f π hπ⟩

end
end Global366.OneLayer
#check Global366.OneLayer.one_layer
#check Global366.OneLayer.layerEquiv
#print axioms Global366.OneLayer.pivot_image
#print axioms Global366.OneLayer.add_injective
#print axioms Global366.OneLayer.exact_at_new
#print axioms Global366.OneLayer.forget_surjective
#print axioms Global366.OneLayer.layerEquiv
#print axioms Global366.OneLayer.one_layer
