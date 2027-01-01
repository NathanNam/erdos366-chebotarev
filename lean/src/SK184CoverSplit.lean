import OAI.NumberTheory.Beal.JetBounds.Cover
import OAI.NumberTheory.Beal.NeutralSubstitution.Periods

/-! The Frobenius-one specialization of JetBounds.Cover can use a different
finite list of bands for each automorphism. The iteration below keeps a
single input fixed. Only the last joint step uses all conjugates. -/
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

/-- A split place permits arbitrary downward shifts without replacing
the conjugate or requiring a profile for any other conjugate. -/
theorem shiftSplit184 (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (hfrob : frob v = 1)
    {c : Cut} {f : ℝ → ℝ} (hf : Window 0 f)
    (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val)
    (hx : L.RealizesProfile W c f x) (n : ℕ) :
    L.RealizesProfile W c (fun r => f ((v.resPrime.val:ℝ)^n * r)) x := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have hp := prime_gt v.resPrime
    have h := pow_pos (one_pos.trans hp) n
    simp_rw [pow_succ,mul_assoc]
    apply (realizesProfile_frob_iff lower hk hu (hf.dilate h) ?_).mpr
    · rw [hfrob,one_smul]
      exact ih
    · intro r hr
      refine le_trans ?_ (low _ (mul_pos h hr))
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hr.le (one_le_pow₀ hp.le)) (hf.le (mul_pos h hr))

/-- Any sufficiently low band can be supplied from this one input's
own cover, with finitely many nonnegative prime shifts. -/
theorem periodSplit184 (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (hfrob : frob v = 1)
    {ι : Type} [Fintype ι] {D : ι → Band} (ht : 0 ≤ t)
    (cover : NeutralSubstitution.Covers v.resPrime D)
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
    (D j.1).up 0 t ((v.resPrime.val:ℝ)^j.2.val * r)
  have hf j : Window 0 (f j) :=
    ((D j.1).window_up ..).dilate (pow_pos pp _)
  refine ScaledModel.RealizesProfile.of_cover (f := f) (s := Finset.univ) ?_
    (fun j _ => (hf j).toRadial) (R.window_up ..).toRadial ?_
  · rintro ⟨i,n⟩ _
    refine shiftSplit184 lower hk hu hfrob ((D i).window_up ..) ?_ (hx i) n.val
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
        (zpow_le_one_of_nonpos₀ hp.le h.le)))
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hn₀
    rw [zpow_natCast] at hn
    have lt : n < N := by
      by_contra! ge
      exact hN.not_ge ((mul_le_mul (pow_le_pow_right₀ hp.le ge) hr'.1 R.pos.le
        (pow_pos pp _).le).trans (hn.2.le.trans (hz i (Finset.mem_univ _))))
    refine ⟨⟨i,n,lt.trans (Nat.lt_succ_self _)⟩,Finset.mem_univ _,?_⟩
    rw [R.up_of_mem _ _ hr']
    exact ((D i).up_of_mem _ _ hn).ge
  · exact ⟨(z,0),Finset.mem_univ _,
      (R.up_of_notMem _ _ hr').trans_le ((hf _).le hr)⟩

/-- The global minimum selects one common low period even when the
band lists have different sizes and positions for every automorphism.
The reduction to a residue observation is the original period_at. -/
theorem coversSplit184 (lower : Lower K) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (hfrob : frob v = 1)
    {ι : Gal(K/ℚ) → Type} [∀ σ, Fintype (ι σ)] {D : ∀ σ, ι σ → Band}
    (ht : 0 ≤ t) (cover : ∀ σ, NeutralSubstitution.Covers v.resPrime (D σ))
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
  refine periodSplit184 lower hk hu hfrob ht (cover σ) (low σ) (hx σ) R ?_
  exact fun j => hi.trans_le (ha ⟨σ,j⟩ (Finset.mem_univ _))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shiftSplit184
#print axioms Erdos366.Skeleton.Neutral.periodSplit184
#print axioms Erdos366.Skeleton.Neutral.coversSplit184
