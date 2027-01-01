import P18ExactPivot

/-! Identify a pivot quotient S/(ξ) / U with A/(z), linearly
for the S-action on the latter induced by θ. -/
namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet
variable {S A : Type} [CommRing S] [CommRing A]

theorem residue_layer (ξ : S) (θ : S →+* A)
    (ker : ∀ x, θ x = 0 ↔ ξ ∣ x) (surj : Function.Surjective θ)
    (U : Submodule S (Trunc ξ 1)) (z : A)
    (hz : ∀ x, mk ξ 1 x ∈ U ↔ z ∣ θ x) :
    letI : Module S (A ⧸ Ideal.span ({z} : Set A)) :=
      Module.compHom (A ⧸ Ideal.span ({z} : Set A)) θ
    Nonempty ((A ⧸ Ideal.span ({z} : Set A)) ≃ₗ[S] (Trunc ξ 1 ⧸ U)) := by
  let Z := Ideal.span ({z} : Set A)
  let _ : Module S (A ⧸ Z) := Module.compHom (A ⧸ Z) θ
  let f : S →ₗ[S] (A ⧸ Z) :=
    { toFun := fun x => Z.mkQ (θ x)
      map_add' := by intro x y; rw [map_add,map_add]
      map_smul' := by
        intro c x
        change Z.mkQ (θ (c * x)) = θ c • Z.mkQ (θ x)
        rw [map_mul,← map_smul,smul_eq_mul] }
  have fz (x : S) : f x = 0 ↔ z ∣ θ x := by
    change Z.mkQ (θ x) = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton
  let g : Trunc ξ 1 →ₗ[S] (A ⧸ Z) :=
    (Ideal.span ({ξ^1} : Set S)).liftQ f (by
      intro x hx
      rw [LinearMap.mem_ker,fz,(ker x).mpr (by simpa using Ideal.mem_span_singleton.mp hx)]
      exact dvd_zero _)
  have gz (y : Trunc ξ 1) : g y = 0 ↔ y ∈ U := by
    obtain ⟨x,rfl⟩ := mk_surj ξ 1 y
    exact (fz x).trans (hz x).symm
  let e := U.liftQ g (fun y hy => LinearMap.mem_ker.mpr ((gz y).mpr hy))
  have h : Function.Bijective e := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro y
      obtain ⟨t,rfl⟩ := U.mkQ_surjective y
      change g t = 0 → U.mkQ t = 0
      rw [gz,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact id
    · intro y
      obtain ⟨a,rfl⟩ := Z.mkQ_surjective y
      obtain ⟨x,rfl⟩ := surj a
      exact ⟨U.mkQ (mk ξ 1 x),rfl⟩
  exact ⟨(LinearEquiv.ofBijective e h).symm⟩

end
end Erdos366.Layer
