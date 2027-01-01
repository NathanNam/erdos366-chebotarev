import SK184CoverDef
import OAI.NumberTheory.Beal.JetBounds.Cover

/-! Use a full Frobenius orbit per shift, so every input is preserved
and each automorphism can use its own cover at any unramified place. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.ProbeCalculus.BProbe
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8000

variable {K : Type} [Field K] [NumberField K]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {x : W.Val (fun _ => 𝓞 K)} {I : Sector} {t : ℝ}
  [IsGalois ℚ K] [Profiles]

/-- Tracking one input through n shifts requires precisely the profile
of its nth Frobenius conjugate. -/
theorem shiftFrob184 (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    {c : Cut} {f : ℝ → ℝ} (hf : Window 0 f)
    (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val)
    (n : ℕ) (hx : L.RealizesProfile W c f ((frob v)^n • x)) :
    L.RealizesProfile W c (fun r => f ((v.resPrime.val:ℝ)^n * r)) x := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    have hp := prime_gt v.resPrime
    have h := pow_pos (one_pos.trans hp) n
    simp_rw [pow_succ,mul_assoc]
    apply (realizesProfile_frob_iff lower hk hu (hf.dilate h) ?_).mpr
    · apply ih
      rw [← mul_smul, ← pow_succ]
      exact hx
    · intro r hr
      refine le_trans ?_ (low _ (mul_pos h hr))
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hr.le (one_le_pow₀ hp.le)) (hf.le (mul_pos h hr))

/-- The scalar input is unchanged after any whole number of orbits. -/
theorem shiftOrbit184 (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    {e : ℕ} (hpow : (frob v)^e = 1)
    {c : Cut} {f : ℝ → ℝ} (hf : Window 0 f)
    (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val)
    (hx : L.RealizesProfile W c f x) (n : ℕ) :
    L.RealizesProfile W c (fun r => f ((v.resPrime.val:ℝ)^(n*e) * r)) x := by
  refine shiftFrob184 lower hk hu hf low (n*e) ?_
  rw [Nat.mul_comm,pow_mul,hpow,one_pow,one_smul]
  exact hx

/-- Any sufficiently low band can be supplied from this one input's
own cover, with finitely many nonnegative prime shifts. -/
theorem periodOrbit184 (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    {e : ℕ} (he : 0 < e) (hpow : (frob v)^e = 1)
    {ι : Type} [Fintype ι] {D : ι → Band} (ht : 0 ≤ t)
    (cover : CoversOrbit184 v.resPrime e D)
    (low : ∀ i, t * (D i).hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ i, L.RealizesProfile W (.full I) ((D i).up 0 t) x)
    (R : Band) (hR : ∀ i, R.hi ≤ (D i).lo) :
    L.RealizesProfile W (.full I) (R.up 0 t) x := by
  have : Nonempty ι := (cover 1 one_pos).nonempty
  obtain ⟨z,_,hz⟩ := Finset.univ.exists_max_image (fun i => (D i).hi) Finset.univ_nonempty
  have hp := prime_gt v.resPrime
  have pp := one_pos.trans hp
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((D z).hi / R.lo) hp
  rw [div_lt_iff₀ R.pos] at hN
  let f (j : ι × Fin (N+1)) (r : ℝ) :=
    (D j.1).up 0 t ((v.resPrime.val:ℝ)^(j.2.val * e) * r)
  have hf j : Window 0 (f j) :=
    ((D j.1).window_up ..).dilate (pow_pos pp _)
  refine ScaledModel.RealizesProfile.of_cover (f := f) (s := Finset.univ) ?_
    (fun j _ => (hf j).toRadial) (R.window_up ..).toRadial ?_
  · rintro ⟨i,n⟩ _
    refine shiftOrbit184 lower hk hu hpow ((D i).window_up ..) ?_ (hx i) n.val
    intro r hr
    by_cases hd : r ∈ D i
    · rw [(D i).up_of_mem _ _ hd,max_eq_right ht,mul_comm]
      exact (mul_le_mul_of_nonneg_left hd.2.le ht).trans (low i)
    · rw [(D i).up_of_notMem _ _ hd,mul_zero]
      exact mul_nonneg hk.le (log_prime_pos _).le
  intro r hr
  by_cases hr' : r ∈ R
  · obtain ⟨i,n,hn⟩ := cover r hr
    have hn₀ : 0 ≤ n := by
      by_contra! h
      have lt : r < (D i).lo := hr'.2.trans_le (hR i)
      exact lt.not_ge (hn.1.trans (mul_le_of_le_one_left hr.le
        (zpow_le_one_of_nonpos₀ hp.le (mul_nonpos_of_nonpos_of_nonneg h.le (Int.natCast_nonneg e)))))
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hn₀
    have hcast : (n:ℤ) * (e:ℤ) = ((n*e : ℕ) : ℤ) := by norm_cast
    rw [hcast,zpow_natCast] at hn
    have lt : n < N := by
      by_contra! ge
      have hne : N ≤ n*e := ge.trans (Nat.le_mul_of_pos_right n he)
      exact hN.not_ge ((mul_le_mul (pow_le_pow_right₀ hp.le hne) hr'.1 R.pos.le
        (pow_pos pp _).le).trans (hn.2.le.trans (hz i (Finset.mem_univ _))))
    refine ⟨⟨i,n,lt.trans (Nat.lt_succ_self _)⟩,Finset.mem_univ _,?_⟩
    rw [R.up_of_mem _ _ hr']
    exact ((D i).up_of_mem _ _ hn).ge
  · exact ⟨(z,0),Finset.mem_univ _,
      (R.up_of_notMem _ _ hr').trans_le ((hf _).le hr)⟩

/-- The global minimum selects one common low period even when the
band lists have different sizes and positions for every automorphism.
The reduction to a residue observation is the original period_at. -/
theorem coversOrbit184 (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    {ι : Gal(K/ℚ) → Type} [∀ σ, Fintype (ι σ)] {D : ∀ σ, ι σ → Band}
    (ht : 0 ≤ t) (cover : ∀ σ, CoversOrbit184 v.resPrime (Nat.card (Gal(K/ℚ))) (D σ))
    (low : ∀ σ i, t * (D σ i).hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ σ i, L.RealizesProfile W (.full I) ((D σ i).up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  obtain ⟨i,_⟩ := cover 1 1 one_pos
  have : Nonempty (Σ σ, ι σ) := ⟨⟨1,i⟩⟩
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image
    (fun j : Σ σ, ι σ => (D j.1 j.2).lo) Finset.univ_nonempty
  have hp := one_pos.trans (prime_gt v.resPrime)
  let R := Strip.period v.resPrime _ (div_pos (D a.1 a.2).pos hp)
  have hi : R.hi = (D a.1 a.2).lo := mul_div_cancel₀ _ hp.ne'
  refine period_at lower hk hu (D := R) (I := I) rfl ht ?_ ?_
  · rw [hi]
    exact (mul_le_mul_of_nonneg_left (D a.1 a.2).lt.le ht).trans (low a.1 a.2)
  intro σ
  refine periodOrbit184 lower hk hu (e := Nat.card (Gal(K/ℚ))) Nat.card_pos pow_card_eq_one' ht (cover σ) (low σ) (hx σ) R ?_
  exact fun j => hi.trans_le (ha ⟨σ,j⟩ (Finset.mem_univ _))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shiftFrob184
#print axioms Erdos366.Skeleton.Neutral.shiftOrbit184
#print axioms Erdos366.Skeleton.Neutral.periodOrbit184
#print axioms Erdos366.Skeleton.Neutral.coversOrbit184
