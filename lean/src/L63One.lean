import L63Prime

/-! The cyclic case of the shifted length formula, proved directly on the
quotient over S. The condition testing a bracket uses the base order. -/
namespace Global366.Jet.L63
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
open OAI.NumberTheory.Transcendence.Arith.Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} (F : Fontaine p)

variable {S : Type} [CommRing S] (up : F.A →+* S)
    (s : ℤ) (ev : S →+* ℂ_[p]) (ξ : S)
    (hup : ∀ a : F.A, ev (up a) = evalA F s a)
    (hb : ∀ x, ‖ev x‖ ≤ 1) (hξ : ∀ x, ev x = 0 ↔ ξ ∣ x)

include hξ in
theorem equal_mod (u x y : S) (he : ev x = ev y) :
    Ideal.Quotient.mk (Ideal.span ({u,ξ} : Set S)) x =
    Ideal.Quotient.mk (Ideal.span ({u,ξ} : Set S)) y := by
  rw [Ideal.Quotient.eq,Ideal.mem_span_pair]
  obtain ⟨b,h⟩ := (hξ (x-y)).mp (by rw [map_sub,he,sub_self])
  exact ⟨0,b,by rw [zero_mul, zero_add, mul_comm, h]⟩

include hup hb hξ in
theorem bracket_mem_pair {t : F.A} (ht : t ∈ F.T) (ht0 : t ≠ 0)
    {a : F.A} (ha : a ∈ F.T) (ha0 : a ≠ 0) :
    up a ∈ Ideal.span ({up t,ξ} : Set S) ↔ ord p (F.θ t) ≤ ord p (F.θ a) := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨b,c,h⟩
    apply (eval_le F s ha ha0 ht ht0).mp
    have ze := (hξ ξ).mpr (dvd_refl _)
    rw [← hup,← h,map_add,map_mul,map_mul,ze,mul_zero,add_zero,hup,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb b)
  · intro h
    obtain ⟨b,e⟩ := map_dvd up (teich_dvd F ht ht0 ha ha0 h)
    exact ⟨b,0,by rw [zero_mul,add_zero,mul_comm,e]⟩

include hup hb hξ in
theorem one_layer {t : F.A} (ht : t ∈ F.T) (ht0 : t ≠ 0) :
    RRefined F up (S ⧸ Ideal.span ({up t,ξ} : Set S)) (ord p (F.θ t)) := by
  let I := Ideal.span ({up t,ξ} : Set S)
  let q := Ideal.Quotient.mk I
  let _ : Module F.A (S ⧸ I) := Module.compHom _ up
  have act (a : F.A) : a • q 1 = q (up a) := by
    change up a • q 1 = _
    rw [map_one]
    change q (up a) * 1 = _
    exact mul_one _
  obtain ⟨P,hP,hP0,he,hpos,_⟩ := prime_lift F s
  refine refine_cyclic F (S ⧸ I) (q 1) ?_ ?_ ⟨t,ht,ht0,rfl⟩ P hP hP0 hpos ?_
  · intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a,ha,h⟩ := lift_value F s (ev y) (hb y)
    refine ⟨a,ha,?_⟩
    rw [act]
    exact equal_mod ev ξ hξ (up t) (up a) y ((hup _).trans h)
  · intro a ha ha0
    rw [act,show q = Ideal.Quotient.mk I from rfl,Ideal.Quotient.eq_zero_iff_mem]
    exact bracket_mem_pair F up s ev ξ hup hb hξ ht ht0 ha ha0
  · rw [act,act]
    apply equal_mod ev ξ hξ
    rw [hup,hup,he,map_natCast]

end
end Global366.Jet.L63
