import L62WittPrime
import JetFilteredPair
import JetSplice
import Mathlib.Tactic.Ring

/-! Successive quotients of the actual truncated Witt module by a nonzero
Teichmüller element. The injection between consecutive levels multiplies by p. -/

namespace Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets SymStep

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

section
variable {R : Type} [CommRing R] [IsDomain R] {c t : R}

/-- A prime not dividing t acts regularly modulo t. -/
theorem regular_mod (hc : Prime c) (hct : ¬ c ∣ t) {x : R} (hd : t ∣ c * x) :
    t ∣ x := by
  obtain ⟨u,hu⟩ := hd
  have hcu : c ∣ t * u := ⟨x,hu.symm⟩
  obtain ⟨v,rfl⟩ := (hc.dvd_or_dvd hcu).resolve_left hct
  exact ⟨v, mul_left_cancel₀ hc.ne_zero (hu.trans (mul_left_comm _ _ _))⟩

private abbrev layer (c t : R) (L : ℕ) := Ideal.span ({c ^ L,t} : Set R)

private theorem layer_cancel (hc : Prime c) (hct : ¬ c ∣ t) (L : ℕ) (x : R) :
    c * x ∈ layer c t (L+1) ↔ x ∈ layer c t L := by
  rw [layer, layer, Ideal.mem_span_pair, Ideal.mem_span_pair, pow_succ]
  constructor
  · rintro ⟨u,v,h⟩
    have hd : t ∣ c * (x - u * c ^ L) := by
      refine ⟨v, ?_⟩
      rw [mul_sub, ← h]
      ring
    obtain ⟨w,hw⟩ := regular_mod hc hct hd
    exact ⟨u,w,by rw [mul_comm w, ← hw, add_sub_cancel]⟩
  · rintro ⟨u,v,rfl⟩
    exact ⟨u,c * v, by ring⟩

private theorem layer_exact (hc : Prime c) (hct : ¬ c ∣ t) (L : ℕ) :
    ∃ f : (R ⧸ layer c t L) →ₗ[R] (R ⧸ layer c t (L+1)),
    ∃ g : (R ⧸ layer c t (L+1)) →ₗ[R] (R ⧸ Ideal.span ({c,t} : Set R)),
      Function.Injective f ∧ LinearMap.range f = LinearMap.ker g ∧ Function.Surjective g := by
  let I := layer c t L
  let J := layer c t (L+1)
  let K := Ideal.span ({c,t} : Set R)
  have hIJ : I ≤ Submodule.comap (LinearMap.mulLeft R c) J :=
    fun x hx => (layer_cancel hc hct L x).mpr hx
  have hJK : J ≤ K := by
    intro x hx
    obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp hx
    exact Ideal.mem_span_pair.mpr ⟨u * c ^ L,v,by rw [pow_succ,mul_assoc]⟩
  let f := I.mapQ J (LinearMap.mulLeft R c) hIJ
  let g := Submodule.factor hJK
  have hf (x : R) : f (I.mkQ x) = J.mkQ (c * x) := rfl
  have hg (x : R) : g (J.mkQ x) = K.mkQ x := rfl
  refine ⟨f,g,?_,?_,?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x
    obtain ⟨x,rfl⟩ := I.mkQ_surjective x
    rw [hf]
    intro hx
    exact (Submodule.Quotient.mk_eq_zero I).mpr
      ((layer_cancel hc hct L x).mp ((Submodule.Quotient.mk_eq_zero J).mp hx))
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := I.mkQ_surjective x
      rw [LinearMap.mem_ker, hf, hg]
      exact (Submodule.Quotient.mk_eq_zero K).mpr
        (Ideal.mem_span_pair.mpr ⟨x,0,by ring⟩)
    · obtain ⟨y,rfl⟩ := J.mkQ_surjective y
      rw [LinearMap.mem_ker, hg]
      intro hy
      obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp ((Submodule.Quotient.mk_eq_zero K).mp hy)
      refine ⟨I.mkQ u, ?_⟩
      rw [hf]
      exact (Submodule.Quotient.eq J).mpr
        (Ideal.mem_span_pair.mpr ⟨0,-v,by ring⟩)
  · intro y
    obtain ⟨y,rfl⟩ := K.mkQ_surjective y
    exact ⟨J.mkQ y, hg y⟩

end

theorem cut_refined (p : Nat.Primes) (t : (prism p).A) (ht : t ∈ (prism p).T)
    (hn : t ≠ 0) (L : ℕ) :
    Refined (prism p)
      ((prism p).A ⧸ Ideal.span ({(p.val : (prism p).A) ^ L,t} : Set _))
      ((L : ℝ) * ord p ((prism p).θ t)) := by
  induction L with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    let I := layer (p.val : (prism p).A) t 0
    have : Subsingleton ((prism p).A ⧸ I) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨x,rfl⟩ := I.mkQ_surjective x
      obtain ⟨y,rfl⟩ := I.mkQ_surjective y
      exact (Submodule.Quotient.eq I).mpr
        (Ideal.mem_span_pair.mpr ⟨x-y,0,by simp⟩)
    exact Refined.zero ((prism p).A ⧸ I)
  | succ L ih =>
    obtain ⟨f,g,hf,hfg,hg⟩ := layer_exact (p_prime p) (p_not_dvd p t ht hn) L
    rw [Nat.cast_succ, add_mul, one_mul]
    exact refined_exact (prism p) f g hf hfg hg ih (refined_pair (prism p) ht hn)

#print axioms regular_mod
#print axioms cut_refined

end
end Global366.Jet.L62
