import JetSplice
import Mathlib.Tactic.Ring

/-! Layers of the truncated jet. The exact sequence adapts the one for the
two-generator cutoff in L62Witt.lean, now over a general commutative ring
and using only regularity of the second parameter modulo the first. -/
namespace Global366.Jet.L63
open OAI.NumberTheory.Beal.Jets

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Coordinatewise divisibility transfers regularity modulo t to a free algebra. -/
theorem free_regular {A : Type} [CommRing A] (S : Type) [CommRing S] [Algebra A S]
    [Module.Free A S] {c t : A} (h : ∀ a : A, t ∣ c * a → t ∣ a)
    (x : S) (hx : algebraMap A S t ∣ algebraMap A S c * x) : algebraMap A S t ∣ x := by
  obtain ⟨y,hy⟩ := hx
  let B := Module.Free.chooseBasis A S
  rw [← Algebra.smul_def, ← Algebra.smul_def] at hy
  have hc := congrArg B.repr hy
  rw [map_smul, map_smul] at hc
  rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Finset.dvd_sum
  intro i _
  rw [Algebra.smul_def]
  apply dvd_mul_of_dvd_left
  apply map_dvd
  apply h
  refine ⟨B.repr y i, ?_⟩
  simpa only [Finsupp.smul_apply, smul_eq_mul] using DFunLike.congr_fun hc i

section
variable {R : Type} [CommRing R] {c t : R}

private abbrev layer (c t : R) (L : ℕ) := Ideal.span ({c ^ L,t} : Set R)

private theorem layer_cancel (hreg : ∀ a : R, t ∣ c * a → t ∣ a) (L : ℕ) (x : R) :
    c * x ∈ layer c t (L+1) ↔ x ∈ layer c t L := by
  rw [layer, layer, Ideal.mem_span_pair, Ideal.mem_span_pair, pow_succ]
  constructor
  · rintro ⟨u,v,h⟩
    have hd : t ∣ c * (x - u * c ^ L) := by
      refine ⟨v, ?_⟩
      rw [mul_sub, ← h]
      ring
    obtain ⟨w,hw⟩ := hreg _ hd
    exact ⟨u,w,by rw [mul_comm w, ← hw, add_sub_cancel]⟩
  · rintro ⟨u,v,rfl⟩
    exact ⟨u,c * v, by ring⟩

private theorem layer_exact (hreg : ∀ a : R, t ∣ c * a → t ∣ a) (L : ℕ) :
    ∃ f : (R ⧸ layer c t L) →ₗ[R] (R ⧸ layer c t (L+1)),
    ∃ g : (R ⧸ layer c t (L+1)) →ₗ[R] (R ⧸ Ideal.span ({c,t} : Set R)),
      Function.Injective f ∧ LinearMap.range f = LinearMap.ker g ∧ Function.Surjective g := by
  let I := layer c t L
  let J := layer c t (L+1)
  let K := Ideal.span ({c,t} : Set R)
  have hIJ : I ≤ Submodule.comap (LinearMap.mulLeft R c) J :=
    fun x hx => (layer_cancel hreg L x).mpr hx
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
      ((layer_cancel hreg L x).mp ((Submodule.Quotient.mk_eq_zero J).mp hx))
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

/-- Each successive quotient of the ξ-filtration is the order-one quotient. -/
theorem layers {p : Nat.Primes} (F : Fontaine p) {S : Type} [CommRing S]
    (up : F.A →+* S) {t ξ : S} {r : ℝ} (h : ∀ a : S, t ∣ ξ * a → t ∣ a)
    (one : RRefined F up (S ⧸ Ideal.span ({t, ξ} : Set S)) r) (j : ℕ) :
    RRefined F up (S ⧸ Ideal.span ({t, ξ^j} : Set S)) ((j : ℝ) * r) := by
  rw [Set.pair_comm t ξ] at one
  rw [Set.pair_comm t (ξ^j)]
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    let I := layer ξ t 0
    have : Subsingleton (S ⧸ I) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨x,rfl⟩ := I.mkQ_surjective x
      obtain ⟨y,rfl⟩ := I.mkQ_surjective y
      exact (Submodule.Quotient.eq I).mpr
        (Ideal.mem_span_pair.mpr ⟨x-y,0,by simp⟩)
    let _ : Module F.A (S ⧸ I) := Module.compHom _ up
    exact Refined.zero (S ⧸ I)
  | succ j ih =>
    obtain ⟨f,g,hf,hfg,hg⟩ := layer_exact h j
    rw [Nat.cast_succ, add_mul, one_mul]
    exact rrefined_exact F up f g hf hfg hg ih one

#print axioms free_regular
#print axioms layer_cancel
#print axioms layer_exact
#print axioms layers

end
end Global366.Jet.L63
