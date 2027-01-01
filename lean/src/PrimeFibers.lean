import BS78Finish
import Mathlib.NumberTheory.RamificationInertia.Galois

namespace Erdos366.MomentProof
open Real NumberField Erdos366.BatchGate Erdos366.LogWindow Erdos366.MomentGate
open OAI.NumberTheory.Transcendence.Arith Filter IsDedekindDomain
open scoped Classical nonZeroDivisors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable (E : Type) [Field E] [NumberField E]

def primes (t : ℝ) : Finset ℕ :=
  (Finset.range (⌊exp t⌋₊ + 1)).filter Nat.Prime

def indices (t : ℝ) (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊exp t⌋₊).filter fun k => (p:ℝ)^k ≤ exp t

theorem in_primes {t : ℝ} {p : ℕ} :
    p ∈ primes t ↔ (p:ℝ) ≤ exp t ∧ p.Prime := by
  rw [primes,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (exp_pos _).le]

theorem in_indices {t : ℝ} {p k : ℕ} (hp : p.Prime) :
    k ∈ indices t p ↔ 1 ≤ k ∧ (p:ℝ)^k ≤ exp t := by
  rw [indices, Finset.mem_filter,Finset.mem_Icc]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Nat.le_floor ?_⟩,h.2⟩⟩
  have lt : k < p^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le k)
  exact le_trans (by exact_mod_cast lt.le) h.2

def above (p k : ℕ) : Finset (FinPlace E) :=
  (Places E {p}).filter fun v => v.f ∣ k

theorem in_above {v : FinPlace E} {p k : ℕ} :
    v ∈ above E p k ↔ v.resPrime.val = p ∧ v.f ∣ k := by
  rw [above,Finset.mem_filter,mem_places,Finset.mem_singleton]

abbrev Triple := Σ _ : ℕ, Σ _ : ℕ, FinPlace E

def triples (t : ℝ) : Finset (Triple E) :=
  (primes t).sigma fun p => (indices t p).sigma (above E p)

theorem in_triples {t : ℝ} {p k : ℕ} {v : FinPlace E} :
    (⟨p,k,v⟩ : Triple E) ∈ triples E t ↔
      v.resPrime.val = p ∧ v.f ∣ k ∧ 1 ≤ k ∧ (p:ℝ)^k ≤ exp t := by
  simp only [triples,Finset.mem_sigma,in_above,in_primes]
  constructor
  · rintro ⟨⟨_,hp⟩,hk,hv,hd⟩
    exact ⟨hv,hd,(in_indices hp).mp hk⟩
  · rintro ⟨rfl,hd,hk,hx⟩
    have hp := v.resPrime.property
    exact ⟨⟨le_trans (by exact_mod_cast Nat.le_pow hk : (v.resPrime.val:ℝ) ≤
      (v.resPrime.val:ℝ)^k) hx,hp⟩,(in_indices hp).mpr ⟨hk,hx⟩,rfl,hd⟩

def toPair (x : Triple E) : Ideal (𝓞 E) × ℕ := (x.2.2.asIdeal,x.2.1 / x.2.2.f)

theorem toPair_mem {t : ℝ} {x : Triple E} (h : x ∈ triples E t) :
    toPair E x ∈ powers E (exp t) := by
  obtain ⟨p,k,v⟩ := x
  obtain ⟨rfl,hd,hk,hx⟩ := (in_triples E).mp h
  refine (mem_powers E).mpr ⟨v.prime, Nat.div_pos (Nat.le_of_dvd hk hd) v.f_pos,?_⟩
  simp only [v.absNorm_eq,Nat.cast_pow,← pow_mul,Nat.mul_div_cancel' hd]
  exact hx

theorem toPair_inj {t : ℝ} {x y : Triple E} (h : x ∈ triples E t) (g : y ∈ triples E t)
    (eq : toPair E x = toPair E y) : x = y := by
  obtain ⟨p,k,v⟩ := x
  obtain ⟨q,l,w⟩ := y
  obtain ⟨rfl,hd,_⟩ := (in_triples E).mp h
  obtain ⟨rfl,he,_⟩ := (in_triples E).mp g
  change (v.asIdeal,k/v.f) = (w.asIdeal,l/w.f) at eq
  obtain rfl := HeightOneSpectrum.asIdeal_injective (Prod.mk.inj eq).1
  have eq' := congrArg (v.f * ·) (Prod.mk.inj eq).2
  rw [Nat.mul_div_cancel' hd,Nat.mul_div_cancel' he] at eq'
  rw [eq']

theorem toPair_onto {t : ℝ} {w : Ideal (𝓞 E) × ℕ} (hw : w ∈ powers E (exp t)) :
    ∃ x, ∃ _ : x ∈ triples E t, toPair E x = w := by
  obtain ⟨P,j⟩ := w
  obtain ⟨hp,hj,hx⟩ := (mem_powers E).mp hw
  let v : FinPlace E := HeightOneSpectrum.ofPrime hp
  refine ⟨⟨v.resPrime.val,v.f*j,v⟩,
    (in_triples E).mpr ⟨rfl,dvd_mul_right _ _,Nat.mul_pos v.f_pos hj,?_⟩,?_⟩
  · change (Ideal.absNorm v.asIdeal:ℝ)^j ≤ exp t at hx
    rwa [v.absNorm_eq,Nat.cast_pow,← pow_mul] at hx
  · change (P,v.f*j/v.f) = (P,j)
    rw [Nat.mul_div_cancel_left _ v.f_pos]

def coefficient (p k : ℕ) : ℝ := ∑ v ∈ above E p k, (v.f:ℝ)

def term (t : ℝ) (p k : ℕ) : ℝ :=
  log p / (p:ℝ)^k * idealRatio E (t - log ((p:ℝ)^k))

theorem weight_eq {t : ℝ} {x : Triple E} (h : x ∈ triples E t) :
    weight E t (toPair E x) = x.2.2.f * term E t x.1 x.2.1 := by
  obtain ⟨p,k,v⟩ := x
  obtain ⟨rfl,hd,_⟩ := (in_triples E).mp h
  simp only [weight,toPair,term,v.absNorm_eq,Nat.cast_pow,← pow_mul,
    Nat.mul_div_cancel' hd,Real.log_pow]
  ring

theorem regroup (t : ℝ) :
    (∑ w ∈ powers E (exp t), weight E t w) =
      ∑ p ∈ primes t, ∑ k ∈ indices t p, coefficient E p k * term E t p k := by
  symm
  calc
    _ = ∑ x ∈ triples E t, x.2.2.f * term E t x.1 x.2.1 := by
      simp only [triples,Finset.sum_sigma,coefficient,Finset.sum_mul]
    _ = _ := Finset.sum_bij (fun x _ => toPair E x) (fun _ => toPair_mem E)
      (fun _ hx _ hy => toPair_inj E hx hy) (fun _ => toPair_onto E)
      (fun _ h => (weight_eq E h).symm)

/-- The rational primes beneath divisors of the absolute different. -/
def exceptions : Finset ℕ :=
  ((Ideal.finite_factors (I := differentIdeal ℤ (𝓞 E)) differentIdeal_ne_bot).toFinset).image
    fun v : FinPlace E => v.resPrime.val

theorem unramified {p : ℕ} (he : p ∉ exceptions E) (v : FinPlace E)
    (hv : v.resPrime.val = p) : v.e = 1 := by
  have hunr : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
    not_dvd_differentIdeal_iff.mp fun hd =>
      he (Finset.mem_image.mpr ⟨v, by rw [Set.Finite.mem_toFinset]; exact hd, hv⟩)
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

theorem inertia_same [IsGalois ℚ E] {v w : FinPlace E}
    (h : v.resPrime.val = w.resPrime.val) : v.f = w.f := by
  have eq : v.asIdeal.under ℤ = w.asIdeal.under ℤ := by rw [v.under_int,w.under_int,h]
  have hw : w.asIdeal.LiesOver (v.asIdeal.under ℤ) := (Ideal.liesOver_iff _ _).mpr eq
  exact Ideal.inertiaDeg_eq_of_isGaloisGroup (v.asIdeal.under ℤ) v.asIdeal w.asIdeal
    (E ≃ₐ[ℚ] E)

def degree : ℝ := Module.finrank ℚ E

theorem degree_pos : 0 < degree E := by
  unfold degree
  exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ E)

theorem degree_eq {p : ℕ} (hp : p.Prime) :
    ∑ v ∈ Places E {p}, (v.deg : ℝ) = degree E := by
  have h : AboveAll (Places E {p}) p := fun v hv =>
    (mem_places _ _).mpr (Finset.mem_singleton.mpr hv)
  have c := total_degree _ p hp h
  rw [Finset.filter_true_of_mem (fun v hv => Finset.mem_singleton.mp
      ((mem_places _ _).mp hv)),RingOfIntegers.rank] at c
  unfold degree
  exact_mod_cast c

theorem coeff_nonneg (p k : ℕ) : 0 ≤ coefficient E p k :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem coeff_le {p : ℕ} (hp : p.Prime) (k : ℕ) : coefficient E p k ≤ degree E := by
  rw [← degree_eq E hp]
  refine (Finset.sum_le_sum (s:=above E p k)
    (f := fun v => (v.f:ℝ)) (g := fun v => (v.deg:ℝ)) fun v _ => ?_).trans ?_
  · exact_mod_cast (Nat.le_mul_of_pos_left _ v.e_pos : v.f ≤ v.deg)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      Nat.cast_nonneg _

theorem coeff_split {p : ℕ} (hp : p.Prime) (h : Split E p) :
    coefficient E p 1 = degree E := by
  have law (v : FinPlace E) (hv : v ∈ Places E {p}) := h v
    (Finset.mem_singleton.mp ((mem_places _ _).mp hv))
  unfold coefficient above
  rw [Finset.filter_true_of_mem (fun v hv => by rw [(law v hv).2]), ← degree_eq E hp]
  exact Finset.sum_congr rfl fun v hv => by rw [FinPlace.deg, (law v hv).1, one_mul]

theorem coeff_zero [IsGalois ℚ E] {p : ℕ} (he : p ∉ exceptions E)
    (hn : ¬Split E p) : coefficient E p 1 = 0 := by
  have empty : above E p 1 = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun v hv => hn ?_
    obtain ⟨hp,hf⟩ := (in_above E).mp hv
    intro w hw
    exact ⟨unramified E he w hw,
      (inertia_same E (v:=w) (w:=v) (hw.trans hp.symm)).trans (Nat.eq_one_of_dvd_one hf)⟩
  rw [coefficient,empty,Finset.sum_empty]

theorem first_coefficient [IsGalois ℚ E] (P : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (he : p ∉ P ∪ exceptions E) :
    coefficient E p 1 = if p ∉ P ∧ Split E p then degree E else 0 := by
  rw [Finset.mem_union,not_or] at he
  by_cases h : Split E p
  · rw [ite_eq_left ⟨he.1,h⟩,coeff_split E hp h]
  · rw [ite_eq_right (fun g => h g.2),coeff_zero E he.2 h]

end
end Erdos366.MomentProof
