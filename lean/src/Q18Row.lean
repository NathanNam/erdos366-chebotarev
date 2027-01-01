import P18Source

namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Global366 Global366.Jet
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

variable [IsGalois ℚ E] [Fintype ι] [DecidableEq ι] (τ : ι → Slot p E)
variable (L M : Col ((prism p).R E) m →ₗ[((prism p).R E)] (ι → ((prism p).R E))) (q : ι → ℕ) (i : ι) (d : ((prism p).R E))

/-- Only the later pivot needs the error to vanish. -/
def Adequate : Prop :=
  ∀ c, (∀ j, j ≠ i → parameter τ j ^ q j ∣ L c j) →
    parameter τ i ^ q i ∣ M c i - d * L c i

omit [Fintype ι] [DecidableEq ι] in
theorem divided_transfer (ha : Adequate τ L M q i d)
    (k : ι → ℕ) (hk : ∀ j, j ≠ i → k j = q j) (hi : k i < q i)
    (x : Col ((prism p).R E) m) (hx : requests (parameter τ) L k x = 0)
    (z : ((prism p).R E)) (he : L x i = parameter τ i ^ k i * z) :
    ∃ y, M x i = parameter τ i ^ k i * y ∧ direction τ i y = direction τ i d * direction τ i z := by
  have hd := ha x (fun j hj => by rw [← hk j hj]; exact (req_zero ..).mp hx j)
  obtain ⟨t,ht⟩ := (pow_dvd_pow (parameter τ i) hi).trans hd
  refine ⟨d*z + parameter τ i*t,?_,?_⟩
  · rw [sub_eq_iff_eq_add.mp ht,he,pow_succ]
    ring
  · rw [map_add,map_mul,map_mul,(vanishes τ i _).mpr (dvd_refl _),zero_mul,add_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem principal_transfer (ha : Adequate τ L M q i d)
    (k : ι → ℕ) (hk : ∀ j, j ≠ i → k j = q j) (hi : k i < q i)
    (eq : ∀ c, requests (parameter τ) L k c = 0 ↔ requests (parameter τ) M k c = 0)
    (z : OC p) (he : ∀ a, a ∈ readings (parameter τ) (direction τ) L k i ↔ z ∣ a)
    (a : OC p) :
    a ∈ readings (parameter τ) (direction τ) M k i ↔ (direction τ i d * z) ∣ a := by
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩
    have ho := (eq x).mpr hx
    obtain ⟨w,hw⟩ := (req_zero ..).mp ho i
    obtain ⟨t,ht,hd⟩ := divided_transfer τ L M q i d ha k hk hi x ho w hw
    have hyt : y = t := ((regular τ i).pow (k i)).left (hy.symm.trans ht)
    rw [hyt,hd]
    exact mul_dvd_mul_left _ ((he _).mp ⟨x,w,ho,hw,rfl⟩)
  · rintro ⟨r,rfl⟩
    obtain ⟨x,w,hx,hw,hs⟩ := (he (z*r)).mpr (dvd_mul_right _ _)
    obtain ⟨t,ht,hd⟩ := divided_transfer τ L M q i d ha k hk hi x hx w hw
    exact ⟨x,t,(eq x).mp hx,ht,by rw [hd,← hs,mul_assoc]⟩

theorem one_change (hl : Pivots τ L) (hm : Pivots τ M)
    (ha : Adequate τ L M q i d) (hd : direction τ i d ≠ 0)
    (hother : ∀ c j, j ≠ i → L c j = M c j) :
    colength τ M q = colength τ L q +
      (q i : ℝ) * ((p.val:ℝ)^(-(τ i).1) * (-Real.log ‖(direction τ i d : ℂ_[p])‖)) := by
  let r := fun n => Function.update q i n
  let D := (p.val:ℝ)^(-(τ i).1) * (-Real.log ‖(direction τ i d : ℂ_[p])‖)
  have aux (n : ℕ) (hn : n ≤ q i) :
      (∀ c, requests (parameter τ) L (r n) c = 0 ↔ requests (parameter τ) M (r n) c = 0) ∧
      colength τ M (r n) = colength τ L (r n) + (n:ℝ) * D := by
    induction n with
    | zero =>
      have same : requests (parameter τ) L (r 0) = requests (parameter τ) M (r 0) := by
        apply LinearMap.ext
        intro x
        funext j
        change mk (parameter τ j) (r 0 j) (L x j) = mk (parameter τ j) (r 0 j) (M x j)
        by_cases hj : j = i
        · subst j
          rw [← sub_eq_zero,← map_sub,mk_zero_iff]
          simp [r]
        rw [hother _ _ hj]
      constructor
      · intro c; rw [same]
      · unfold colength mass Coker
        rw [same,Nat.cast_zero,zero_mul,add_zero]
    | succ n ih =>
      obtain ⟨eq,ht⟩ := ih (Nat.le_of_succ_le hn)
      have hi : r n i < q i := by simpa [r] using hn
      have hk (j) (hj : j ≠ i) : r n j = q j := by simp [r,hj]
      have hr : r (n+1) = bump (r n) i := by
        funext j
        by_cases hj : j = i <;> simp [bump,r,hj]
      rw [hr]
      constructor
      · intro c
        by_cases hx : requests (parameter τ) L (r n) c = 0
        · obtain ⟨z,hz⟩ := (req_zero ..).mp hx i
          obtain ⟨y,hy,hy'⟩ := divided_transfer τ L M q i d ha _ hk hi c hx z hz
          rw [next_zero _ _ _ _ i _ hx (regular τ i) (vanishes τ i) _ hz,
            next_zero _ _ _ _ i _ ((eq c).mp hx) (regular τ i) (vanishes τ i) _ hy,
            hy',mul_eq_zero_iff_left hd]
        · have drop (A : Col ((prism p).R E) m →ₗ[((prism p).R E)] (ι → ((prism p).R E)))
              (h : requests (parameter τ) A (bump (r n) i) c = 0) :
              requests (parameter τ) A (r n) c = 0 :=
            (congrArg (dropAt (parameter τ) (r n) i) h).trans (map_zero _)
          exact iff_of_false (fun h => hx (drop L h)) (fun h => hx ((eq c).mpr (drop M h)))
      · obtain ⟨z,hz,he⟩ := hl.principal (r n) i
        have hh := principal_transfer τ L M q i d ha _ hk hi eq z he
        rw [hm.contribution _ _ _ (mul_ne_zero hd hz) hh,hl.contribution _ _ z hz he,ht]
        have h1 : (direction τ i d : ℂ_[p]) ≠ 0 := fun h => hd (Subtype.ext h)
        have h2 : (z : ℂ_[p]) ≠ 0 := fun h => hz (Subtype.ext h)
        rw [Subring.coe_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr h1)
          (norm_ne_zero_iff.mpr h2),Nat.cast_succ]
        unfold D
        ring
  simpa [r,D] using (aux (q i) le_rfl).2

/-- A diagonal change by d. The same row contributes on exactly
q i levels, including the case of no contribution at order zero. -/
theorem rescale (hl : Pivots τ L) (hm : Pivots τ M)
    (hd : direction τ i d ≠ 0)
    (hother : ∀ c j, j ≠ i → L c j = M c j) (hi : ∀ c, M c i = d * L c i) :
    colength τ M q = colength τ L q +
      (q i : ℝ) * ((p.val:ℝ)^(-(τ i).1) * (-Real.log ‖(direction τ i d : ℂ_[p])‖)) := by
  refine one_change τ L M q i d hl hm ?_ hd hother
  intro c _
  rw [hi,sub_self]
  exact dvd_zero _

/-- Add an arbitrary integral multiple of a different row at this slot
of at least the same order. Its effect on colength is zero. -/
theorem shear (hl : Pivots τ L) (hm : Pivots τ M)
    (hother : ∀ c j, j ≠ i → L c j = M c j)
    (j : ι) (hj : j ≠ i) (hs : τ j = τ i) (hord : q i ≤ q j)
    (hi : ∀ c, M c i = L c i + d * L c j) :
    colength τ M q = colength τ L q := by
  have ha : Adequate τ L M q i 1 := by
    intro c hc
    rw [hi,one_mul,add_sub_cancel_left]
    have h : parameter τ j = parameter τ i := by unfold parameter; rw [hs]
    rw [← h]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hord).trans (hc j hj)) _
  have h := one_change τ L M q i 1 hl hm ha (by rw [map_one]; exact one_ne_zero) hother
  simpa only [map_one,Subring.coe_one,norm_one,Real.log_one,neg_zero,mul_zero,add_zero] using h

end
end Erdos366.Layer
