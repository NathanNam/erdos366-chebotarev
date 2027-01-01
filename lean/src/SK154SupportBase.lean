import SK149End

/-! Placewise cofinite vanishing before summing with the local weights. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}

omit [IsGalois ℚ E] in
theorem stage_eventually_unit {z : E} (hz : z ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : PPlace E p.val, v.val.abv z = 1 := by
  filter_upwards [eventually_unit_at hz] with p hp
  intro v
  rw [← norm_atPlace p v]
  simpa [VExact] using hp v

theorem stage_away (s : Finset Nat.Primes) : ∀ᶠ p : Nat.Primes in cofinite, p ∉ s :=
  eventually_cofinite.mpr (by simp)

theorem stage_contact {H : Mesh} {q : Profile (Aut E)} (hq : H.Step q) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : PPlace E p.val,
      fullContactAt (H.z 0) H.M v q = 0 := by
  have hd : (discr E : E) ≠ 0 := by exact_mod_cast discr_ne_zero E
  filter_upwards [eventually_unit_at hd, large_prime_band (H.z H.N) H.positive] with p hd' hlarge
  intro v
  have hv := (hd' v).log_eq
  rw [map_intCast] at hv
  unfold fullContactAt
  apply mul_eq_zero_of_right
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  rw [fullFn_zero hq H.positive hlarge hv H.M v hu.1,zero_div]

theorem stage_fixed_zero (p : Nat.Primes) (hp : 192 ≤ p.val) : Fixed.localContact p = 0 := by
  rw [Fixed.localContact_eq]
  apply sum_eq_zero
  intro i hi
  rw [List.mem_toFinset, PrimeTrace.mem_exps p.prop] at hi
  have hl : p.val^1 ≤ p.val^i := Nat.pow_le_pow_right p.prop.pos hi.1
  rw [pow_one] at hl
  omega

theorem stage_jet (d : Presentation x y P S L n) (b : Stage d)
    (hw : Wdata x y b.family) (hy : d.ExactFamily b.Y b.family)
    (hxy : Nonrational x y) (he : Even n) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : PPlace E p.val,
      (b.family p v).w = 0 ∧ vol p (Jet.integrand (b.Y p v)) = 0 := by
  have hx : x ≠ 0 := by simpa using hxy.2 0
  have hd : (discr E : E) ≠ 0 := by exact_mod_cast discr_ne_zero E
  obtain ⟨U,hu⟩ := goodOutside x y hxy
  obtain ⟨W,hW⟩ := hw.2
  filter_upwards [stage_eventually_unit hx,stage_eventually_unit hxy.1,eventually_unit_at hd,
    stage_away U, stage_away W, stage_away ((range 192).subtype Nat.Prime)] with p px py pd pU pW pl
  intro v
  have hp : 192 ≤ p.val := le_of_not_gt (fun h => pl (mem_subtype.mpr (mem_range.mpr h)))
  have hz := hW p pW v
  refine ⟨hz,?_⟩
  have hr := d.represents hy p v
  have hfit := hw.1 p v
  have hgain := gain_place_zero (by omega : 5 ≤ p.val) hfit hz (hu p pU v _ hfit)
  have height : Global366.logSize p v x y = 0 := by
    simp [Global366.logSize,px v,py v]
  have hdelta := (pd v).log_eq
  rw [map_intCast] at hdelta
  have h := mark_local (b.Y p v) hr he
  rw [gainAt_eq hr hfit,hgain,height,stage_fixed_zero p hp] at h
  simp only [powerAt,RealLocal.delta,disc,SymStep.ord,hdelta,mul_zero,zero_mul,zero_div,sub_zero,add_zero] at h
  rw [Jet.integrated_eq _ he]
  exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast Module.finrank_pos.ne')

end
end Erdos366.Skeleton.Neutral
