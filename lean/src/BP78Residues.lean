import BP78Survive

namespace Erdos366.CollisionGate
open NumberField
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {E V : Type} [Field E] [NumberField E] [Fintype V] {p : ℕ} [Fact p.Prime]

def Separated (φ : V → 𝓞 E →+* ZMod p) := Function.Injective fun v => RingHom.ker (φ v)

omit [NumberField E] in
theorem onto (φ : V → 𝓞 E →+* ZMod p) (h : Separated φ) (a : V → ZMod p) :
    ∃ x : 𝓞 E, ∀ v, φ v x = a v := by
  choose t ht using fun v => ZMod.ringHom_surjective (φ v) (a v)
  have H : Pairwise (Function.onFun IsCoprime fun v => RingHom.ker (φ v)) := by
    intro i j ne
    have hi := RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective (φ i))
    have hj := RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective (φ j))
    exact Ideal.isCoprime_of_isMaximal (fun e => ne (h e))
  obtain ⟨x,hx⟩ := Ideal.exists_forall_sub_mem_ideal H t
  refine ⟨x,fun v => ?_⟩
  have z := RingHom.mem_ker.mp (hx v)
  rwa [map_sub,ht,sub_eq_zero] at z

omit [NumberField E] in
theorem impose (φ : V → 𝓞 E →+* ZMod p) (h : Separated φ) (a : V → ZMod p)
    (A : ℕ) (co : Nat.Coprime A p) (z : 𝓞 E) :
    ∃ x : 𝓞 E, (∀ v, φ v x = a v) ∧ (A : 𝓞 E) ∣ x-z := by
  obtain ⟨t,ht⟩ := onto φ h a
  have cop : IsCoprime (A : 𝓞 E) (p : 𝓞 E) := by
    simpa only [map_natCast] using co.isCoprime.map (Int.castRingHom (𝓞 E))
  obtain ⟨u,w,e⟩ := cop
  let x := z + u * A * (t-z)
  refine ⟨x,fun v => ?_,?_⟩
  · have b := congrArg (φ v) e
    rw [map_add,map_mul,map_mul,map_natCast,map_natCast,CharP.cast_eq_zero (ZMod p) p,
      mul_zero,add_zero,map_one] at b
    unfold x
    rw [map_add,map_mul,map_mul,map_natCast,b,map_sub,ht,one_mul,add_sub_cancel]
  · unfold x
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem small_lift (φ : V → 𝓞 E →+* ZMod p) (h : Separated φ) (a : V → ZMod p)
    (A : ℕ) (hA : 0 < A) (co : Nat.Coprime A p) (z : 𝓞 E) :
    ∃ x : 𝓞 E, (∀ v, φ v x = a v) ∧ (A : 𝓞 E) ∣ x-z ∧
      ∀ σ : E →+* ℂ, ‖σ x‖ ≤ (((A*p)/2:ℕ):ℝ) * Erdos366.RingGate.mass σ := by
  obtain ⟨y,r,d⟩ := impose φ h a A co z
  obtain ⟨x,q,w⟩ := Erdos366.RingGate.centered y (A*p) (Nat.mul_pos hA (Fact.out : p.Prime).pos)
  rw [Nat.cast_mul] at q
  refine ⟨x,fun v => ?_,?_,w⟩
  · obtain ⟨t,e⟩ := q
    have b := congrArg (φ v) e
    rwa [map_sub,r,map_mul,map_mul,map_natCast,map_natCast,
      CharP.cast_eq_zero (ZMod p) p,mul_zero,zero_mul,sub_eq_zero] at b
  · rw [← sub_add_sub_cancel x y z]
    exact dvd_add (dvd_trans (dvd_mul_right _ _) q) d

end
end Erdos366.CollisionGate
