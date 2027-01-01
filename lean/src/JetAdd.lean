import JetLength

/-! Additivity by lifting chains and multiplying annihilators. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes}
variable (F : Fontaine p) {M N P : Type} [AddCommGroup M] [Module F.A M]
    [AddCommGroup N] [Module F.A N] [AddCommGroup P] [Module F.A P]

theorem chain_map (f : M →ₗ[F.A] N) (hf : Function.Injective f)
    {U V : Submodule F.A M} {c : ℝ} (h : Chain F U V c) :
    Chain F (U.map f) (V.map f) c := by
  induction h with
  | step le lb =>
    refine .step (Submodule.map_mono le) ?_
    intro a ha hn hac
    refine lb a ha hn ?_
    intro x hx
    obtain ⟨u,hu,he⟩ := hac (f x) ⟨x,hx,rfl⟩
    rw [← map_smul] at he
    exact hf he ▸ hu
  | trans _ _ ih ik => exact .trans ih ik

theorem chain_comap (g : N →ₗ[F.A] P) (hg : Function.Surjective g)
    {U V : Submodule F.A P} {c : ℝ} (h : Chain F U V c) :
    Chain F (U.comap g) (V.comap g) c := by
  induction h with
  | @step U V c le lb =>
    refine .step (Submodule.comap_mono le) ?_
    intro a ha hn hac
    refine lb a ha hn ?_
    intro x hx
    obtain ⟨y,rfl⟩ := hg x
    have e : g (a • y) ∈ U := hac y hx
    rwa [map_smul] at e
  | trans _ _ ih ik => exact .trans ih ik

theorem cross_mul (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] P)
    (hfg : LinearMap.range f = LinearMap.ker g)
    {U V : Submodule F.A N} (hUV : U ≤ V) {a b : F.A}
    (ha : Cross F (U.comap f) (V.comap f) a)
    (hb : Cross F (U.map g) (V.map g) b) :
    Cross F U V (a*b) := by
  intro x hx
  obtain ⟨u, hu, he⟩ := hb (g x) ⟨x,hx,rfl⟩
  have hy : b • x - u ∈ LinearMap.range f := by
    rw [hfg, LinearMap.mem_ker, map_sub, map_smul, he, sub_self]
  obtain ⟨y, hy⟩ := hy
  have h : f (a • y) ∈ U := ha y (show f y ∈ V from
    hy.symm ▸ V.sub_mem (V.smul_mem b hx) (hUV hu))
  rw [map_smul, hy, smul_sub] at h
  rw [mul_smul]
  simpa only [sub_add_cancel] using U.add_mem h (U.smul_mem a hu)

theorem val_mul {a b : F.A} (ha : a ∈ F.T) (hb : b ∈ F.T) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ord p (F.θ (a*b)) = ord p (F.θ a) + ord p (F.θ b) := by
  have e1 : F.θ a ≠ 0 := fun e => ha0 (F.T_zero_of ha e)
  have e2 : F.θ b ≠ 0 := fun e => hb0 (F.T_zero_of hb e)
  simp only [ord, map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr e1)
    (norm_ne_zero_iff.mpr e2), neg_add, add_div]

theorem sized_exact (f : M →ₗ[F.A] N) (g : N →ₗ[F.A] P)
    (hf : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
    (hg : Function.Surjective g) {c d : ℝ} (hM : Sized F M c) (hP : Sized F P d) :
    Sized F N (c + d) := by
  obtain ⟨l, w, hw, cw⟩ := hM
  obtain ⟨r, v, hv, cv⟩ := hP
  constructor
  · have h₁ := chain_map F f hf l
    have h₂ := chain_comap F g hg r
    rw [Submodule.map_bot, Submodule.map_top, hfg] at h₁
    rw [Submodule.comap_bot, Submodule.comap_top] at h₂
    exact .trans h₁ h₂
  · refine ⟨fun U => w (U.comap f) + v (U.map g), ?_, ?_⟩
    · dsimp only
      rw [Submodule.comap_bot, LinearMap.ker_eq_bot.mpr hf, Submodule.map_bot,
        Submodule.comap_top, Submodule.map_top, LinearMap.range_eq_top.mpr hg]
      linarith
    intro U V h ε he
    obtain ⟨a,ha,ha0,hac,ha'⟩ := cw (U.comap f) (V.comap f) (Submodule.comap_mono h)
      _ (half_pos he)
    obtain ⟨b,hb,hb0,hbc,hb'⟩ := cv (U.map g) (V.map g) (Submodule.map_mono h)
      _ (half_pos he)
    refine ⟨a*b, F.T.mul_mem ha hb, mul_ne_zero ha0 hb0, cross_mul F f g hfg h hac hbc, ?_⟩
    rw [val_mul F ha hb ha0 hb0]
    linarith

#print axioms chain_map
#print axioms chain_comap
#print axioms cross_mul
#print axioms val_mul
#print axioms sized_exact
end
end Global366.Jet
