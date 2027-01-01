import MarkQuartic
import Orbit93

/-! An algebraic companion cannot be perpendicular at every embedding.
The key issue is that the conjugate of the mark parameter cannot be
represented by one field element simultaneously at all complex places. -/
namespace Global366.Mark24
open Polynomial Read366
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {A : ℤ} {E : Type*} [Field E] [NumberField E]
variable {Z u r s : E}

private theorem octic_root {K : Type*} [Field K] [CharZero K] {u : K} (hu : FullPoly (A:K) u=0) :
    aeval (u^3) ((Orbit93.P (-A-1)).map (Int.castRingHom ℚ)) = 0 := by
  simp [Orbit93.P,map_ofNat]
  unfold FullPoly at hu
  linear_combination hu

/-- The images of a fixed sixth power include all quartic roots.
This holds in every number field containing u. -/
theorem lift_quart (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u=0)
    {z : ℂ} (hz : quart A z=0) : ∃ τ : E →ₐ[ℚ] ℂ, (τ u)^6=z := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 6)
  have hw' : FullPoly (A:ℂ) w = 0 := by rw [full_quart,hw,hz]
  have hi := Orbit93.irreducible_Q (-A-1) (by linarith)
  have hm := minpoly.eq_of_irreducible_of_monic hi (octic_root hu)
    ((Orbit93.monic_P _).map _)
  have he : aeval (w^3) (minpoly ℚ (u^3)) = 0 := by
    rw [← hm]
    exact octic_root hw'
  obtain ⟨τ,hτ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun t => ⟨IsIntegral.of_finite ℚ t,IsAlgClosed.splits _⟩) he
  rw [map_pow] at hτ
  refine ⟨τ,?_⟩
  rw [show 6=3*2 by decide,pow_mul,hτ,←pow_mul]
  exact hw

theorem no_conjugate (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u=0)
    (v : E) : ¬∀ τ : E →ₐ[ℚ] ℂ, τ v=conj (τ u) := by
  intro hyp
  obtain ⟨w,hw,hr⟩ := real_quart hA
  obtain ⟨σ,hσ⟩ := lift_quart hA hu hw
  have he : v^6=u^6 := σ.injective (by
    change σ (v^6)=σ (u^6)
    rw [map_pow,map_pow,hyp,←map_pow,hσ,hr])
  obtain ⟨z,hz,hn⟩ := nonreal_quart hA
  obtain ⟨τ,hτ⟩ := lift_quart hA hu hz
  exact hn (by rw [←hτ,map_pow,←hyp,←map_pow,he,map_pow])

/-- Hexagonal orthogonality forces a scalar ratio, when expressed in
the same cube-root coordinates as the cover. -/
theorem orthogonal_equation {W U R S : ℂ} (hw : W^2+W+1=0)
    (ho : gramPair (1-U) (W-W^2*U) R S = 0) :
    (1-W)*R-(1+2*W)*S = conj U*((2+W)*R+(1+2*W)*S) := by
  have h := gramPair_expand (1-U) (W-W^2*U) R S
  rw [ho,map_sub,map_one,map_sub,map_mul,root_conj_sq hw,root_conj hw,
    show W^2 = -1-W by linear_combination hw] at h
  linear_combination -h

/-- A fixed algebraic row perpendicular to the cover mark at all
embeddings vanishes. No Galois condition on the number field is needed. -/
theorem global_perpendicular_zero (hA : A ≤ -(2^60))
    (hu : FullPoly (A:E) u=0) (hz : Z^2+Z+1=0)
    (ho : ∀ τ : E →ₐ[ℚ] ℂ, gramPair (τ (1-u)) (τ (Z-Z^2*u)) (τ r) (τ s) = 0) :
    r=0 ∧ s=0 := by
  let b := (2+Z)*r + (1+2*Z)*s
  let a := (1-Z)*r - (1+2*Z)*s
  have he (τ : E →ₐ[ℚ] ℂ) : τ a = conj (τ u) * τ b := by
    have hw : (τ Z)^2+τ Z+1=0 := by simpa using congrArg τ hz
    have hi := ho τ
    simp only [map_sub,map_mul,map_pow,map_one] at hi
    simpa only [a,b,map_mul,map_sub,map_add,map_ofNat,map_one] using orthogonal_equation hw hi
  by_cases hb : b=0
  · obtain ⟨w,hw,_⟩ := real_quart hA
    obtain ⟨τ,_⟩ := lift_quart hA hu hw
    have ha : a=0 := τ.injective (by change τ a=τ 0; rw [he,hb,map_zero,mul_zero])
    have hr : r=0 := by
      have h : 3*r=0 := by unfold a at ha; unfold b at hb; linear_combination ha+hb
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    refine ⟨hr,?_⟩
    have hne : 1+2*Z ≠ 0 := by
      intro ht
      have hn : (3:E)=0 := by linear_combination 4*hz-(1+2*Z)*ht
      norm_num at hn
    unfold b at hb
    rw [hr,mul_zero,zero_add] at hb
    exact (mul_eq_zero.mp hb).resolve_left hne
  · apply False.elim
    apply no_conjugate hA hu (a/b)
    intro τ
    have ht : τ b ≠ 0 := fun h => hb (τ.injective (h.trans (map_zero τ).symm))
    rw [map_div₀,he,mul_div_cancel_right₀ _ ht]

theorem no_global_partner (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u=0)
    (hz : Z^2+Z+1=0) (hr : r ≠ 0 ∨ s ≠ 0) :
    ∃ τ : E →ₐ[ℚ] ℂ, gramPair (τ (1-u)) (τ (Z-Z^2*u)) (τ r) (τ s) ≠ 0 := by
  by_contra! ho
  obtain ⟨hr',hs'⟩ := global_perpendicular_zero hA hu hz ho
  exact hr.elim (fun h => h hr') (fun h => h hs')

end
end Global366.Mark24
#print axioms Global366.Mark24.lift_quart
#print axioms Global366.Mark24.no_conjugate
#print axioms Global366.Mark24.orthogonal_equation
#print axioms Global366.Mark24.global_perpendicular_zero
#print axioms Global366.Mark24.no_global_partner
