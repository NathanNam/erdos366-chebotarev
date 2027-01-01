import BP78Finish
namespace Erdos366.CollisionGate
open Matrix NumberField
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {E V : Type} [Field E] [NumberField E] [Fintype V] {p b : ℕ} [Fact p.Prime]

/-- Having the full number of distinct kernels makes reduction faithful modulo p. -/
theorem full_family (φ : V → 𝓞 E →+* ZMod p) (h : Separated φ)
    (degree : Fintype.card V = Module.finrank ℤ (𝓞 E))
    (x : 𝓞 E) (zero : ∀ v, φ v x = 0) : (p : 𝓞 E) ∣ x := by
  let I : Ideal (𝓞 E) := Ideal.span {(p : 𝓞 E)}
  have kill (v : V) : I ≤ RingHom.ker (φ v) := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [RingHom.mem_ker,map_natCast,CharP.cast_eq_zero (ZMod p) p]
  let f : (𝓞 E ⧸ I) → V → ZMod p := fun z v => Ideal.Quotient.lift I (φ v)
    (fun _ hx => RingHom.mem_ker.mp (kill v hx)) z
  have onto' : Function.Surjective f := by
    intro a
    obtain ⟨z,hz⟩ := onto φ h a
    exact ⟨Ideal.Quotient.mk I z,funext hz⟩
  have eq : Nat.card (𝓞 E ⧸ I) = Nat.card (V → ZMod p) := by
    rw [Nat.card_eq_fintype_card (α := V → ZMod p),Fintype.card_fun,ZMod.card,degree]
    exact Ideal.absNorm_span_natCast (S := 𝓞 E) p
  have : Finite (𝓞 E ⧸ I) := Nat.finite_of_card_ne_zero (by rw [eq];exact Nat.card_pos.ne')
  have bij := (Nat.bijective_iff_surjective_and_card f).mpr ⟨onto',eq⟩
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  apply bij.1
  funext v
  change φ v x = Ideal.Quotient.lift I (φ v) _ 0
  rw [map_zero,zero]

/-- A single lift works for every modulus whose prime support is in Ap. -/
theorem all_widths {φ : V → 𝓞 E →+* ZMod p} (h : Separated φ)
    (degree : Fintype.card V = Module.finrank ℤ (𝓞 E)) {A : ℕ}
    {g : V → Seed (ZMod p) b} {M : Matrix (Fin b) (Fin b) (𝓞 E)}
    (lift : Realizes φ A g M) (H n : ℕ) (support : H ∣ (A*p)^n) :
    IsUnit ((Ideal.Quotient.mk (Ideal.span {(H : 𝓞 E)})).mapMatrix M) := by
  have left : IsCoprime M.det (A : 𝓞 E) := by
    let u := Ideal.Quotient.mk (Ideal.span {(A : 𝓞 E)})
    have e : u.mapMatrix M = u.mapMatrix 1 := by
      ext i j
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (lift.2.1 i j))
    have q : u M.det = u 1 := by rw [RingHom.map_det,e,map_one,det_one,map_one]
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp q)
    exact ⟨1,-t,by linear_combination ht⟩
  have right : IsCoprime M.det (p : 𝓞 E) := by
    have units (v : V) : IsUnit (φ v M.det) := by
      rw [RingHom.map_det,RingHom.mapMatrix_apply,lift.1,← Matrix.isUnit_iff_isUnit_det]
      exact (g v).isUnit
    choose w hw using fun v => isUnit_iff_exists_inv.mp (units v)
    obtain ⟨y,hy⟩ := onto φ h w
    obtain ⟨t,ht⟩ := full_family φ h degree (M.det*y-1) fun v => by
      rw [map_sub,map_mul,hy,hw,map_one,sub_self]
    exact ⟨y,-t,by linear_combination ht⟩
  have dv : (H : 𝓞 E) ∣ ((A : 𝓞 E) * p)^n := by
    obtain ⟨m,hm⟩ := support
    exact ⟨↑m,by exact_mod_cast hm⟩
  have gcd := (left.mul_right right).pow_right.of_isCoprime_of_dvd_right dv
  let u := Ideal.Quotient.mk (Ideal.span {(H : 𝓞 E)})
  have z : u H = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have eq := gcd.map u
  rw [z,isCoprime_zero_right,RingHom.map_det,← Matrix.isUnit_iff_isUnit_det] at eq
  exact eq

#print axioms full_family
#print axioms all_widths
end
end Erdos366.CollisionGate
