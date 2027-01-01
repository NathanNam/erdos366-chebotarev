import BO78Finish

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open NumberField OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K]

def mass (σ : K →+* ℂ) : ℝ := ∑ i, ‖σ (RingOfIntegers.basis K i)‖

/-- One representative is small at all embeddings simultaneously. -/
theorem centered (x : 𝓞 K) (m : ℕ) (hm : 0 < m) :
    ∃ y : 𝓞 K, (m : 𝓞 K) ∣ y - x ∧
      ∀ σ : K →+* ℂ, ‖σ y‖ ≤ ((m / 2 : ℕ) : ℝ) * mass σ := by
  let w := RingOfIntegers.basis K
  let a := w.repr x
  let q := fun i => (a i + (m : ℤ) / 2) / (m : ℤ)
  let r := fun i => a i - (m : ℤ) * q i
  have bounds (i) : -((m / 2 : ℕ) : ℤ) ≤ r i ∧ r i ≤ ((m / 2 : ℕ) : ℤ) := by
    have p : 0 < (m : ℤ) := by omega
    have u := Int.emod_lt_of_pos (a i + (m : ℤ) / 2) p
    have l := Int.emod_nonneg (a i + (m : ℤ) / 2) p.ne'
    rw [Int.emod_def] at u l
    unfold r q
    omega
  refine ⟨∑ i, r i • w i, ?_,fun σ => ?_⟩
  · refine ⟨-(∑ i, q i • w i),?_⟩
    have h : ∑ i, a i • w i = x := w.sum_repr x
    conv_lhs => rhs; rw [← h]
    rw [← Finset.sum_sub_distrib,mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [r,zsmul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    ring
  · let f := σ.comp (algebraMap (𝓞 K) K)
    change ‖f _‖ ≤ _
    rw [map_sum,mass,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_zsmul,zsmul_eq_mul,norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    have u := (Int.cast_le (R := ℝ)).mpr (bounds i).2
    have l := (Int.cast_le (R := ℝ)).mpr (bounds i).1
    simp only [Int.cast_neg,Int.cast_natCast] at u l
    exact abs_le.mpr ⟨l,u⟩

theorem stable_step (v : FinPlace K) (x y : 𝓞 K) (h : OneStep v x)
    (d : (v.resPrime.val : 𝓞 K)^2 ∣ y - x) : OneStep v y := by
  have hsq := Ideal.pow_mem_pow v.resPrime_mem 2
  have hi : y - x ∈ v.asIdeal ^ 2 := (v.asIdeal ^ 2).mem_of_dvd d hsq
  have hl : ‖algebraMap K v.place.Completion ((y - x : 𝓞 K) : K)‖ < v.step ^ (-1 : ℤ) := by
    rw [Place.norm_algebraMap]
    refine ((v.mem_pow_iff _ 2).mp hi).trans_lt ?_
    exact (zpow_right_strictMono₀ v.one_lt_step) (by decide)
  rw [RingOfIntegers.coe_eq_algebraMap,map_sub,map_sub] at hl
  unfold OneStep at *
  rw [← h] at hl
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hl.ne
  rw [sub_add_cancel,max_eq_right hl.le] at e
  exact e.trans h

/-- p occurs once in P, even when many sites lie over p. -/
theorem small_step (s : Finset (FinPlace K)) (P : Finset ℕ)
    (hp : ∀ p ∈ P, 0 < p) (hs : ∀ v ∈ s, v.resPrime.val ∈ P) :
    ∃ δ : 𝓞 K, (∀ v ∈ s, OneStep v δ) ∧
      ∀ σ : K →+* ℂ, ‖σ δ‖ ≤ (((∏ p ∈ P, p^2) / 2 : ℕ) : ℝ) * mass σ := by
  obtain ⟨x,hx⟩ := common_step s
  obtain ⟨y,d,h⟩ := centered x (∏ p ∈ P, p^2)
    (Finset.prod_pos fun p h => pow_pos (hp p h) _)
  refine ⟨y,fun v hv => stable_step v x y (hx v hv) (dvd_trans ?_ d),h⟩
  have a := Finset.dvd_prod_of_mem (fun p : ℕ => p^2) (hs v hv)
  have a' := map_dvd (Nat.castRingHom (𝓞 K)) a
  change ((v.resPrime.val^2 : ℕ) : 𝓞 K) ∣ _ at a'
  rw [Nat.cast_pow] at a'
  exact a'

open Erdos366.AgreeGate
theorem local_power (v : FinPlace K) {δ : 𝓞 K} (h : OneStep v δ) {m j : ℕ}
    (hm : (m : 𝓞 K) ∈ v.asIdeal ^ j) : (embed v δ)^j ∣ embed v (m : 𝓞 K) := by
  rw [Local.dvd_iff_norm_le]
  change ‖algebraMap K v.place.Completion ((m : 𝓞 K) : K)‖ ≤
    ‖(algebraMap K v.place.Completion (δ : K))^j‖
  rw [Place.norm_algebraMap,norm_pow,show ‖algebraMap K v.place.Completion (δ : K)‖ =
    v.step ^ (-1 : ℤ) from h,← zpow_natCast,← zpow_mul,neg_one_mul]
  exact (v.mem_pow_iff _ _).mp hm

theorem same_vector {O V : Type} [CommRing O] {b : ℕ} (A : Sites O V b)
    (n : V → ℕ) (x y : Fin b → O)
    (h : ∀ v i, ∃ j : ℕ, n v ≤ b*j+i.val ∧
      (A.σ v A.delta)^j ∣ A.σ v (y i - x i)) :
    reduction A n (vector b A.delta y) = reduction A n (vector b A.delta x) := by
  funext v
  rw [reduction_at,reduction_at,at_vector,at_vector]
  apply (reduces (localData A v) _ _).mpr
  change root b (A.σ v A.delta) ^ n v ∣
    vector b (A.σ v A.delta) (A.σ v ∘ y) - vector b (A.σ v A.delta) (A.σ v ∘ x)
  simp only [vector,Function.comp_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨j,hj,d⟩ := h v i
  rw [← sub_mul,← map_sub,← map_sub]
  have hd := map_dvd (base b (A.σ v A.delta)) d
  rw [map_pow,← root_power] at hd
  apply dvd_trans (pow_dvd_pow _ hj)
  rw [pow_add,pow_mul]
  exact mul_dvd_mul_right hd _

open scoped Classical

/-- Reduce a whole alphabet at once. The exponent can depend on the letter
position, the place and the leaf. No mean-square assertion is made. -/
theorem box_letters (s : Finset (FinPlace K)) {b : ℕ} (hb : 0 < b)
    (δ : 𝓞 K) (h : ∀ v ∈ s, OneStep v δ)
    {β : Type} (d : β → ↥s → ℕ) (m : β → Fin b → ℕ)
    (hm : ∀ l i, 0 < m l i)
    (fit : ∀ l (v : ↥s) (i : Fin b), ∃ j : ℕ, d l v ≤ b*j+i.val ∧
      (m l i : 𝓞 K) ∈ v.val.asIdeal ^ j) :
    ∃ L : β → Set (Fin b → 𝓞 K), Labels (actual s hb δ h) (fun _ => 1) L d ∧
      ∀ l, ∀ x ∈ L l, ∀ i, ∀ σ : K →+* ℂ,
        ‖σ (x i)‖ ≤ ((m l i / 2 : ℕ) : ℝ) * mass σ := by
  let A := actual s hb δ h
  let f (l : β) := reduction A (d l) ∘ vector b δ
  have good (l : β) (w : Batch (localData A) (d l)) :
      ∃ y : Fin b → 𝓞 K, f l y = w ∧ ∀ i, ∀ σ : K →+* ℂ,
        ‖σ (y i)‖ ≤ ((m l i / 2 : ℕ) : ℝ) * mass σ := by
    obtain ⟨x,hx⟩ := ((actual_onto s hb δ h (d l)).comp (vector_onto hb δ)) w
    choose y dy by' using fun i => centered (x i) (m l i) (hm l i)
    refine ⟨y,Eq.trans ?_ hx,by'⟩
    apply same_vector A (d l) x y
    intro v i
    obtain ⟨j,le,mem⟩ := fit l v i
    exact ⟨j,le,dvd_trans (local_power v.val (h v.val v.property) mem)
      (map_dvd (embed v.val) (dy i))⟩
  choose g hg bg using good
  let L := fun l => Set.range (g l)
  refine ⟨L,fun l => ?_,?_⟩
  · have eq : digitsAt A (fun _ => 1) L d l = fun x : L l => f l x.val := by
      funext x
      rw [local_eq_global,transformed,Matrix.one_mulVec]
      rfl
    change Function.Bijective (digitsAt A (fun _ => 1) L d l)
    rw [eq]
    refine ⟨?_,fun w => ⟨⟨g l w,⟨w,rfl⟩⟩,hg l w⟩⟩
    rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ e
    change f l (g l u) = f l (g l v) at e
    rw [hg,hg] at e
    subst u
    rfl
  · rintro l _ ⟨w,rfl⟩
    exact bg l w

/-- A lower bound on ordinary rational divisibility suffices, also above
ramified primes. -/
theorem ramified (v : FinPlace K) {H k : ℕ}
    (d : v.resPrime.val ^ k ∣ H) : (H : 𝓞 K) ∈ v.asIdeal ^ (v.e*k) := by
  have a : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal ^ v.e := by
    rw [v.mem_pow_iff,RingOfIntegers.coe_eq_algebraMap,map_natCast,
      v.abv_resPrime,zpow_neg,zpow_natCast,v.step_pow_e]
  rw [pow_mul]
  refine ((v.asIdeal ^ v.e)^k).mem_of_dvd ?_ (Ideal.pow_mem_pow a k)
  have z : ((v.resPrime.val ^ k : ℕ) : 𝓞 K) ∣ (H : 𝓞 K) :=
    map_dvd (Nat.castRingHom (𝓞 K)) d
  rwa [Nat.cast_pow] at z

/-- Identity matrices simultaneously for an arbitrary family of leaf-width
pairs. The first r positions cost one extra rational factor p. -/
theorem width_box (s : Finset (FinPlace K)) {b : ℕ} (hb : 0 < b)
    (δ : 𝓞 K) (h : ∀ v ∈ s, OneStep v δ)
    {β : Type} (H r : β → ℕ) (p : ℕ) (hp : 0 < p)
    (hH : ∀ l, 0 < H l) (hr : ∀ l, r l ≤ b) (k : β → ↥s → ℕ)
    (hk : ∀ l (v : ↥s), v.val.resPrime.val ^ k l v ∣ H l) :
    let n := fun l (v : ↥s) => b*(v.val.e*k l v) +
      if v.val.resPrime.val = p then r l else 0
    ∃ L : β → Set (Fin b → 𝓞 K), Labels (actual s hb δ h) (fun _ => 1) L n ∧
      ∀ l, ∀ x ∈ L l, ∀ i : Fin b, ∀ σ : K →+* ℂ,
        ‖σ (x i)‖ ≤ (((H l * (if i.val < r l then p else 1)) / 2 : ℕ) : ℝ) * mass σ := by
  intro n
  refine box_letters s hb δ h n (fun l i => H l * if i.val < r l then p else 1)
    (fun l i => Nat.mul_pos (hH l) (by split <;> omega)) ?_
  intro l v i
  have a := ramified v.val (hk l v)
  dsimp only [n]
  by_cases ep : v.val.resPrime.val = p
  · rw [ite_eq_left ep]
    by_cases ir : i.val < r l
    · rw [ite_eq_left ir]
      refine ⟨v.val.e*k l v + 1,by rw [Nat.mul_add,Nat.mul_one]; have := hr l; omega,?_⟩
      rw [pow_succ,Nat.cast_mul,← ep]
      exact Ideal.mul_mem_mul a v.val.resPrime_mem
    · rw [ite_eq_right ir,mul_one]
      exact ⟨v.val.e*k l v,by omega,a⟩
  · rw [ite_eq_right ep]
    refine ⟨v.val.e*k l v,by omega,?_⟩
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ a

/-- The bounded common choice retains every clause of Prepared. -/
theorem prepared_small (s : Finset (FinPlace K)) (P : Finset ℕ)
    (hp : ∀ p ∈ P, 0 < p) (hs : ∀ v ∈ s, v.resPrime.val ∈ P) :
    ∃ (δ : 𝓞 K) (h : ∀ v ∈ s, OneStep v δ),
      (∀ σ : K →+* ℂ, ‖σ δ‖ ≤ (((∏ p ∈ P, p^2) / 2 : ℕ) : ℝ) * mass σ) ∧
      ∀ (b : ℕ) (hb : 0 < b), Prepared (actual s hb δ h) := by
  obtain ⟨δ,h,q⟩ := small_step s P hp hs
  refine ⟨δ,h,q,fun b hb => ?_⟩
  have sur := actual_onto s hb δ h
  refine ⟨fun v => ?_,fun n => ⟨sur n,log_card _ n⟩,fun β d =>
    raw_letters (actual s hb δ h) sur d⟩
  have hv := (actual s hb δ h).unitStep v
  exact ⟨extension_dvr hb hv,uniformizer hb hv⟩

#print axioms mass
#print axioms centered
#print axioms stable_step
#print axioms small_step
#print axioms local_power
#print axioms same_vector
#print axioms box_letters
#print axioms ramified
#print axioms width_box
#print axioms prepared_small
end
end Erdos366.RingGate
