import PacketDegree

/-! A degree-sensitive version of the cover argument. Individual
nonnegative tolerances may vary, provided their mean is small.
These are conditional statements. Neither the weighted comparison,
nor the packets nor the finite scan are supplied here. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Weighted93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {S : Finset Nat.Primes} {A : ℤ}

/-- Over one common field, allow an individual trace degree and
tolerance for each mark. Only the mean of the tolerances is bounded. -/
def DegreeCover (A : ℤ) (δ : ℝ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
        (e : K →ₐ[ℚ] ℂ) (Z : K) (U : Idx → K),
          e Z = ζ ∧ (∀ i, e (U i) = R i) ∧
            ∃ w : Idx → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 24 * δ ∧
              ∀ i, HasDegreePacket (1-U i) (Z-Z^2*U i) (w i)

/-- Average the 24 individual estimates without assuming the roots
are distinct. All embeddings are taken in one common Galois field. -/
theorem degree_average {δ : ℝ} (hc : WeightedComparison) (hp : DegreeCover A δ) (R : Idx → ℂ)
    (hR : ∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i))
    (ζ : ℂ) (hζ : ζ^2+ζ+1=0) (hn : ∀ i, notReal ζ (R i))
    (g : Nat.Primes → ℝ)
    (hin : ∀ p ∈ S, Inside Idx (coverPoly A) p (g p))
    (hout : ∀ p : Nat.Primes, p ∉ S → Outside Idx (coverPoly A) p) :
    mass/2 * (∑ p ∈ S, g p * Real.log p.val) - Profile366.contact/2 ≤
      mass/2*((∑ i, Real.log (archSq ζ (R i))) / 24) +
        (Spectral93.C+Spectral93.Dplus)/2 + δ := by
  obtain ⟨K,f,k,G,e,Z,U,rfl,hU,w,hw,hsum,hpack⟩ := hp R hR ζ hζ hn
  have he : R = fun i => e (U i) := funext fun i => (hU i).symm
  subst R
  have hz : Z^2+Z+1=0 := e.injective (by simpa using hζ)
  have hh (p : Nat.Primes) (v : PPlace K p.val) :
      ∃ t : Idx → ℝ, p ∈ S →
        (∀ i, Local p (atPlace p v (1-U i)) (atPlace p v (Z-Z^2*U i)) (t i)) ∧
        (Fintype.card Idx:ℝ)*g p ≤ ∑ i, t i := by
    by_cases hp : p ∈ S
    · obtain ⟨t,ht⟩ := local_list e _ U hR Z hz p v (hin p hp)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨fun _ => 0,fun h => False.elim (hp h)⟩
  choose u hu using hh
  let t : Idx → Gains K := fun i p v => u p v i
  let L := fun i => archMean (1-U i) (Z-Z^2*U i) + (3/4*w i)
  have h (i : Idx) : mass/2 * combined S (t i) - Profile366.contact/2 ≤
      mass * L i + (Spectral93.C+Spectral93.Dplus)/2 := by
    have hnr : Nonreal e (1-U i) (Z-Z^2*U i) := by simpa [Nonreal,notReal] using hn i
    have ho : Off S (1-U i) (Z-Z^2*U i) :=
      fun p hp v => off_list e _ U hR Z hz p v (hout p hp) i
    have hi : On S (1-U i) (Z-Z^2*U i) (t i) := fun p hp v => (hu p v hp).1 i
    obtain ⟨T,hT,hb⟩ := cover_prices hi
    have hnon := nonrational hnr
    have hmark : AtMark (1-U i) (Z-Z^2*U i) (w i) :=
      degree_at_mark hc (hpack i) (cover_imaginary hz) hnon
    have hg := finite_mark (hw i) hmark hnon ho hT
    rw [Asource_eq,height] at hg
    dsimp only [L]
    unfold mass at hg hb ⊢
    linarith only [hg,hb]
  have hv := average_ineq (S:=S) (b:=g) t L (fun p hp v => (hu p v hp).2) h
  dsimp only [L] at hv
  rw [sum_add_distrib,arch_sum e _ U hR Z hz,← mul_sum,cardIdx,
    show ((24:ℕ):ℝ)=24 by norm_num] at hv
  unfold mass at hv ⊢
  linarith only [hv,hsum]

theorem degree_upper {δ : ℝ} {a b : ℕ} (ha : 36 ≤ a) (h : Neighbours a b)
    (hc : WeightedComparison) (hp : DegreeCover (orient a b) δ) :
    Profile366.excess a b ≤ 3/2 * δ := by
  obtain ⟨ap,bp,h3,h2,adj⟩ := h
  have u := hexRoot_coords
  have hA : Profile366.signed a b = 64*((orient a b : ℤ):ℂ) := by
    unfold Profile366.signed orient
    split <;> simp
  obtain ⟨R,hR,hN,hH⟩ := complexFamily a b _ hA hexRoot
    (fun _ z _ hU => all_nonreal ha z hU u.1 u.2)
  have he (z : ℂ) : Read366.evalInt z (coverPoly (orient a b)) = ∏ i, (z-R i) := by
    rw [evalCover,hR]
  let S : Finset Nat.Primes := (primes a b).subtype Nat.Prime
  have mem (p : Nat.Primes) : p ∈ S ↔ p.val ∈ primes a b := Finset.mem_subtype
  let g := fun p => Profile366.score p (a.factorization p) (b.factorization p) (usePlan a p)
  have hin (p : Nat.Primes) (_hp : p ∈ S) : Inside Idx (coverPoly (orient a b)) p (g p.val) := by
    obtain ⟨h1,h2'⟩ := orientation p ap bp adj
    exact inside (regular atTwoComplete atThreeComplete
      (gap ap h3 _ p.prop) (gap bp h2 _ p.prop) h1 h2' _)
  have hout (p : Nat.Primes) (hp : p ∉ S) : Outside Idx (coverPoly (orient a b)) p := by
    have hx := mt (mem p).mpr hp
    simp only [primes,mem_insert,mem_union,not_or] at hx
    have pp := p.prop.two_le
    have z {r : ℕ} (hr : 0<r) (hf : p.val ∉ r.primeFactors) : r.factorization p.val=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hh => hf (Nat.mem_primeFactors.mpr ⟨p.prop,hh,hr.ne'⟩))
    obtain ⟨h1,h2'⟩ := orientation p ap bp adj
    rw [z ap hx.2.2.1,Nat.cast_zero] at h1
    rw [z bp hx.2.2.2,Nat.cast_zero] at h2'
    exact unweighted (by omega) h1 h2' rfl
  have bound := degree_average (S:=S) hc hp R he hexRoot (zeta_eq u.1 u.2) hN (fun p => g p.val) hin hout
  have hsum : (∑ p ∈ S, g p.val * Real.log p.val) = localSum a b (usePlan a) :=
    Finset.sum_subtype_of_mem (fun r => g r * Real.log r) (fun _ hp => prime_mem hp)
  rw [hsum,hH,mark_height _ _ _ u.1 u.2] at bound
  unfold excess mass
  unfold mass at bound
  linarith only [bound]


/-- No presentation is needed outside the established size interval.
The existing arithmetic inequality allows more slack above 2^100. -/
def coverSlack (a : ℕ) : ℝ :=
  0.0514157 + max 0 (0.0102 * (Real.log a - 100*Real.log 2))

theorem degree_cover_solution (hc : LengthComparison)
    (hp : ∀ a : ℕ, 2^60 < a → a < 2^456 → DegreeCover (-(a:ℤ)) (coverSlack a))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  obtain ⟨hw,_,ha⟩ := outside200 scan hm h2 h3
  have hub := Consecutive366.original_bound hm h2 h3
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  have ho : orient (m+1) m = -((m+1:ℕ):ℤ) := by simp [orient]
  have hhi := degree_upper (δ:=coverSlack (m+1)) (by omega) h (length_iff.mp hc)
    (by rw [ho]; exact hp _ ha hub)
  exact (violation200_strong ha.le h hw.le).not_ge hhi

theorem degree_uniform_solution (hc : LengthComparison)
    (hp : ∀ a : ℕ, 2^60 < a → a < 2^456 → DegreeCover (-(a:ℤ)) 0.0514157)
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  apply degree_cover_solution hc _ scan
  intro a ha hb R hR ζ hζ hn
  obtain ⟨K,k,f,g,e,Z,U,hZ,hU,w,hw,hsum,hpack⟩ := hp a ha hb R hR ζ hζ hn
  refine ⟨K,k,f,g,e,Z,U,hZ,hU,w,hw,hsum.trans ?_,hpack⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_left ..)) (by norm_num)

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.degree_average
#print axioms Global366.SlotEnergy.degree_upper
#check Global366.SlotEnergy.degree_cover_solution
#print axioms Global366.SlotEnergy.degree_cover_solution
#check Global366.SlotEnergy.degree_uniform_solution
#print axioms Global366.SlotEnergy.degree_uniform_solution
