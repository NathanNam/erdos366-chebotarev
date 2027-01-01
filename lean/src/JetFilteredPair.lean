import JetFiltration
import JetCyclicPair

/-! The concrete factors A/(p,t), for t a nonzero Teichmüller element.
Apply inverse Frobenius until the valuation of t is at most one. This
permits reduction by the kernel of θ even if t started at high valuation. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p)

open OAI.NumberTheory.Transcendence.Arith.Local

abbrev pairIdeal (t : F.A) := Ideal.span ({(p.val : F.A),t} : Set F.A)
abbrev pairMod (t : F.A) := F.A ⧸ pairIdeal F t

variable {t : F.A} (ht : t ∈ F.T) (hn : t ≠ 0)

include ht hn in
theorem deep_enough : ∃ n : ℕ, ‖(p.val : ℂ_[p])‖ ^ (p.val^n) ≤ ‖F.θ t‖ := by
  have hp := norm_p_lt_one p ℂ_[p]
  obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (mt (F.T_zero_of ht) hn)) hp
  exact ⟨n,(pow_le_pow_of_le_one (norm_nonneg _) hp.le (Nat.lt_pow_self p.prop.one_lt).le).trans h.le⟩

theorem inverse_pow (n : ℕ) {a : F.A} (ha : a ∈ F.T) :
    ‖F.θ ((F.frob n).symm a)‖ ^ (p.val^n) = ‖F.θ a‖ := by
  rw [← norm_pow,← map_pow,← F.frob_teich n (F.frob_mem n ha),RingEquiv.apply_symm_apply]

include ht hn in
theorem pair_mem_bracket {a : F.A} (ha : a ∈ F.T) :
    a ∈ pairIdeal F t ↔ ‖F.θ a‖ ≤ ‖F.θ t‖ := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨u,v,he⟩
    obtain ⟨n,h⟩ := deep_enough F ht hn
    rw [← inverse_pow F n ht] at h
    have hp := le_of_pow_le_pow_left₀ (pow_ne_zero n p.prop.ne_zero) (norm_nonneg _) h
    rw [← inverse_pow F n ha,← inverse_pow F n ht]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← he,map_add,map_mul,map_natCast,map_mul,map_add,map_mul,map_natCast,map_mul]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (F.norm_le _)).trans hp
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (F.norm_le _)
  · intro h
    obtain ⟨v,hv⟩ := F.T_dvd ht ha h
    exact ⟨0,v,by rw [zero_mul,zero_add,mul_comm,← hv]⟩

include ht hn in
theorem pair_reduce (x : F.A) : ∃ a ∈ F.T, x - a ∈ pairIdeal F t := by
  obtain ⟨n,h⟩ := deep_enough F ht hn
  let y := (F.frob n).symm x
  let b := F.bracket (F.θ y)
  have hb : b ∈ F.T := F.bracket_mem _
  have hk : F.param ∣ y-b :=
    F.ker _ (by rw [map_sub,show F.θ b = F.θ y from F.bracket_spec (F.norm_le y),sub_self])
  have hd : F.frob n F.param ∣ x - F.frob n b := by
    simpa only [map_sub,y,RingEquiv.apply_symm_apply] using map_dvd (F.frob n) hk
  refine ⟨F.frob n b,by rw [F.frob_teich n hb]; exact F.T.pow_mem hb _,?_⟩
  have hq : t ∣ F.bracket (p.val:ℂ_[p]) ^ (p.val^n) := by
    apply F.T_dvd ht (F.T.pow_mem (F.bracket_mem _) _)
    rw [map_pow,F.bracket_spec (norm_p_lt_one p _).le,norm_pow]
    exact h
  have hI : F.frob n F.param ∈ pairIdeal F t := by
    rw [Fontaine.param,map_sub,map_natCast,F.frob_teich n (F.bracket_mem _)]
    exact (pairIdeal F t).sub_mem (Ideal.subset_span (by simp))
      ((pairIdeal F t).mem_of_dvd hq (Ideal.subset_span (by simp)))
  exact (pairIdeal F t).mem_of_dvd hd hI

include ht hn in
theorem pair_generator (x : pairMod F t) :
    ∃ a ∈ F.T, a • (pairIdeal F t).mkQ 1 = x := by
  obtain ⟨x,rfl⟩ := (pairIdeal F t).mkQ_surjective x
  obtain ⟨a,ha,h⟩ := pair_reduce F ht hn x
  refine ⟨a,ha,?_⟩
  rw [← map_smul,smul_eq_mul,mul_one]
  exact ((Submodule.Quotient.eq _).mpr h).symm

include ht hn in
theorem pair_criterion {a : F.A} (ha : a ∈ F.T) (han : a ≠ 0) :
    a • (pairIdeal F t).mkQ 1 = 0 ↔ ord p (F.θ t) ≤ ord p (F.θ a) := by
  have ht' : VExact p.val (F.θ t) (ord p (F.θ t)) := VExact.of_log (mt (F.T_zero_of ht) hn)
  have ha' : VExact p.val (F.θ a) (ord p (F.θ a)) := VExact.of_log (mt (F.T_zero_of ha) han)
  rw [← map_smul,smul_eq_mul,mul_one]
  refine (Submodule.Quotient.mk_eq_zero _).trans ((pair_mem_bracket F ht hn ha).trans ?_)
  rw [ht']
  exact ha'.bound_iff

theorem pair_pkilled (x : pairMod F t) : (p.val : F.A) • x = 0 :=
  (ideal_ann_iff (pairIdeal F t) _).mpr (Ideal.subset_span (by simp)) x

include ht hn in
theorem refined_pair_step {M N : Type} [AddCommGroup M] [Module F.A M]
    [AddCommGroup N] [Module F.A N] {c : ℝ}
    (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] pairMod F t)
    (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) (h : Refined F M c) :
    Refined F N (c + ord p (F.θ t)) :=
  Refined.step f g hf hfg hg h (pair_pkilled F) ((pairIdeal F t).mkQ 1)
    (pair_generator F ht hn) (fun _ ha han => pair_criterion F ht hn ha han)
    ⟨t,ht,hn,rfl⟩

include ht hn in
theorem refined_pair : Refined F (pairMod F t) (ord p (F.θ t)) := by
  let U : Submodule F.A (pairMod F t) := ⊥
  have : Subsingleton U := by unfold U; infer_instance
  have e : LinearMap.range U.subtype = LinearMap.ker (LinearMap.id : pairMod F t →ₗ[F.A] _) := by
    simp [U]
  simpa only [zero_add] using refined_pair_step F ht hn U.subtype LinearMap.id
    U.subtype_injective e Function.surjective_id (Refined.zero U)

include ht hn in
theorem length_pair : length F (pairMod F t) = ord p (F.θ t) :=
  Sized.eq_length F (refined_sized F (refined_pair F ht hn))

end
end Global366.Jet


#print axioms Global366.Jet.deep_enough
#print axioms Global366.Jet.inverse_pow
#print axioms Global366.Jet.pair_mem_bracket
#print axioms Global366.Jet.pair_reduce
#print axioms Global366.Jet.pair_generator
#print axioms Global366.Jet.pair_criterion
#print axioms Global366.Jet.pair_pkilled
#print axioms Global366.Jet.refined_pair_step
#print axioms Global366.Jet.refined_pair
#check Global366.Jet.length_pair
#print axioms Global366.Jet.length_pair
