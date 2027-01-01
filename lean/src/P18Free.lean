import JetTable

/-! Spectral 6.18(a), lines 7783–7796. A coordinate attaining the
minimal image valuation and a change of basis for its kernel.
The ambient ring need not be a domain. -/
namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {S A : Type} [CommRing S] [CommRing A] [IsDomain A] [ValuationRing A]
  {m : ℕ}

theorem dividing_column (v : Fin m → A) (s : Finset (Fin m)) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, v i ∣ v j := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s _ ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i,hi,hj⟩ := ih h
      obtain ⟨c,hc|hc⟩ := ValuationRing.cond (v a) (v i)
      · refine ⟨a, Finset.mem_insert_self .., fun j hjs => ?_⟩
        rcases Finset.mem_insert.mp hjs with rfl|hjs
        · exact dvd_refl _
        · exact dvd_trans (show v a ∣ v i from ⟨c,hc.symm⟩) (hj j hjs)
      · refine ⟨i, Finset.mem_insert_of_mem hi, fun j hjs => ?_⟩
        rcases Finset.mem_insert.mp hjs with rfl|hjs
        · exact ⟨c,hc.symm⟩
        · exact hj j hjs
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp

/-- Lift the ratios, fixing the pivot coefficient upstairs to be exactly one. -/
theorem lift_ratios (θ : S →+* A) (surj : Function.Surjective θ)
    (f : (Fin m → S) →ₗ[S] S) (hn : ∃ x, θ (f x) ≠ 0) :
    ∃ (i : Fin m) (g : (Fin m → S) →ₗ[S] S),
      θ (f (Pi.single i 1)) ≠ 0 ∧ g (Pi.single i 1) = 1 ∧
      ∀ x, θ (f x) = θ (f (Pi.single i 1)) * θ (g x) := by
  obtain ⟨z,hz⟩ := hn
  have h : Nonempty (Fin m) := by
    by_contra! he
    have hz0 : z = 0 := funext fun j => isEmptyElim j
    simp [hz0] at hz
  let e (j : Fin m) : Fin m → S := Pi.single j 1
  let v (j : Fin m) := θ (f (e j))
  obtain ⟨i,_,hi⟩ := dividing_column v Finset.univ Finset.univ_nonempty
  have lift (j : Fin m) : ∃ c : S, v j = v i * θ c ∧ (j = i → c = 1) := by
    by_cases hj : j = i
    · exact ⟨1,by simp [hj],fun _ => rfl⟩
    · obtain ⟨a,ha⟩ := hi j (Finset.mem_univ _)
      obtain ⟨b,rfl⟩ := surj a
      exact ⟨b,ha,fun hji => (hj hji).elim⟩
  choose c hc hci using lift
  let g : (Fin m → S) →ₗ[S] S := ∑ j, (c j) • LinearMap.proj j
  have g_apply (x : Fin m → S) : g x = ∑ j, c j * x j := by
    simp [g,LinearMap.sum_apply]
  have h1 : g (e i) = 1 := by
    simp [g_apply,e,Pi.single_apply,hci i rfl]
  have hprod (x : Fin m → S) : θ (f x) = v i * θ (g x) := by
    have hx : x = ∑ j, x j • e j := by
      funext l
      simp [Finset.sum_apply, e, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum,map_sum,g_apply,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,map_mul,map_mul]
    change θ (x j) * v j = _
    rw [hc j]
    ring
  refine ⟨i,g,?_,h1,hprod⟩
  intro hz'
  rw [hprod z, show v i = 0 from hz',zero_mul] at hz
  exact hz rfl

/-- Apply the column operations in coordinates: subtract lifted multiples
of column i and replace column i itself by ξ times that column. -/
theorem kernel_columns (ξ : S) (reg : IsRegular ξ)
    (i : Fin m) (g : (Fin m → S) →ₗ[S] S) (h1 : g (Pi.single i 1) = 1) :
    ∃ B : (Fin m → S) →ₗ[S] (Fin m → S),
      (∀ x, B x = x + (ξ * x i - g x) • Pi.single i 1) ∧
      Function.Injective B ∧ (∀ x, x ∈ LinearMap.range B ↔ ξ ∣ g x) := by
  let e : Fin m → S := Pi.single i 1
  let B : (Fin m → S) →ₗ[S] (Fin m → S) :=
    LinearMap.id + (ξ • LinearMap.proj i - g).smulRight e
  have b (x : Fin m → S) : B x = x + (ξ * x i - g x) • e := rfl
  have he : e i = 1 := Pi.single_eq_same i 1
  have gb (x : Fin m → S) : g (B x) = ξ * x i := by
    rw [b,map_add,map_smul,smul_eq_mul,show g e = 1 from h1,mul_one,add_sub_cancel]
  refine ⟨B,b,?_,fun x => ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have xi : x i = 0 := reg.left (by
      change ξ * x i = ξ * 0
      rw [← gb,hx,map_zero,mul_zero])
    have hh := congrFun hx i
    rw [b,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,xi] at hh
    have hg : g x = 0 := by simpa using hh
    simpa [b,xi,hg] using hx
  · constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y i,gb y⟩
    · rintro ⟨t,ht⟩
      refine ⟨x + (t - x i) • e,?_⟩
      rw [b,Pi.add_apply,Pi.smul_apply,he,smul_eq_mul,mul_one,add_sub_cancel,
        map_add,map_smul,smul_eq_mul,show g e = 1 from h1,mul_one,ht]
      rw [show ξ * t - (ξ * t + (t - x i)) = -(t - x i) by ring,
        neg_smul,add_neg_cancel_right]

/-- A minimum is attained on a coordinate column. The old kernel is identified
with a free module in its given basis, and B maps a fresh copy of the same
free module bijectively onto the next kernel. -/
theorem free_pivot_column (θ : S →+* A) (surj : Function.Surjective θ)
    (ξ : S) (reg : IsRegular ξ) (ker : ∀ x, θ x = 0 ↔ ξ ∣ x)
    (f : (Fin m → S) →ₗ[S] S) (hn : ∃ x, θ (f x) ≠ 0) :
    ∃ (i : Fin m) (B : (Fin m → S) →ₗ[S] (Fin m → S)),
      θ (f (Pi.single i 1)) ≠ 0 ∧ (∀ x, θ (f (Pi.single i 1)) ∣ θ (f x)) ∧
      Function.Injective B ∧ (∀ x, x ∈ LinearMap.range B ↔ θ (f x) = 0) := by
  obtain ⟨i,g,hnz,h1,hprod⟩ := lift_ratios θ surj f hn
  obtain ⟨B,_,hin,hran⟩ := kernel_columns ξ reg i g h1
  refine ⟨i,B,hnz,fun x => ⟨θ (g x),hprod x⟩,hin,fun x => ?_⟩
  rw [hran,hprod,mul_eq_zero_iff_left hnz,ker]

theorem free_pivot (θ : S →+* A) (surj : Function.Surjective θ)
    (ξ : S) (reg : IsRegular ξ) (ker : ∀ x, θ x = 0 ↔ ξ ∣ x)
    (f : (Fin m → S) →ₗ[S] S) (hn : ∃ x, θ (f x) ≠ 0) :
    ∃ (u : Fin m → S) (B : (Fin m → S) →ₗ[S] (Fin m → S)),
      θ (f u) ≠ 0 ∧ (∀ x, θ (f u) ∣ θ (f x)) ∧
      Function.Injective B ∧ (∀ x, x ∈ LinearMap.range B ↔ θ (f x) = 0) := by
  obtain ⟨i,B,h⟩ := free_pivot_column θ surj ξ reg ker f hn
  exact ⟨Pi.single i 1,B,h⟩

end
end Erdos366.Layer
