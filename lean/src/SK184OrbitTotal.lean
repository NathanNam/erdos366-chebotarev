import SK184OrbitIncrement

namespace Erdos366.Skeleton.Neutral
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8200

variable {K : Type} [Field K] [NumberField K]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {ι : Gal(K/ℚ) → Type} [∀ σ, Fintype (ι σ)]
  {I : Sector} {t : ℝ} {D : ∀ σ, ι σ → Band}

variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {J : Type} [Fintype J]

/-- A finite family of taps can use any large place away from the discriminant. The
starting test need only supply each conjugate's own windows, and both
the number of bands and the list of bands may vary from tap to tap. -/
theorem orbitTotal184 [Profiles] [IsGalois ℚ K] (P : System K)
    (c : J → Cut) (Y : J → X → 𝓞 K) (t : J → ℝ)
    (hf : ∀ j, A.Typed (c j).I (Y j)) (ht : ∀ j, 0 ≤ t j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {v : FinPlace K}, v.abv (discr K) = 1 →
      R ≤ Real.log v.resPrime.val → ∀ T : Test K A,
      (∀ j, ∃ (m : ℕ) (D : Gal(K/ℚ) → Fin m → Band),
        (∀ σ, CoversOrbit184 v.resPrime (Nat.card (Gal(K/ℚ))) (D σ)) ∧ ∀ L : ScaledModel P.v₀ 0,
          HasWindows184 (ι := fun _ => Fin m) (c j) L D (t j) (Y j) T) →
      P.C.cost (T + ∑ j, Test.tap ⟨c j,Y j,hf j,0⟩ (t j)) ≤
        P.C.cost T + ε / Real.log v.resPrime.val := by
  let seen (v : FinPlace K) (T : Test K A) := ∀ j,
    ∃ (m : ℕ) (D : Gal(K/ℚ) → Fin m → Band), (∀ σ, CoversOrbit184 v.resPrime (Nat.card (Gal(K/ℚ))) (D σ)) ∧
      ∀ L : ScaledModel P.v₀ 0, HasWindows184 (ι := fun _ => Fin m) (c j) L D (t j) (Y j) T
  let a : J → Test K A := fun j => Test.tap ⟨c j,Y j,hf j,0⟩ (t j)
  suffices h : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ {v : FinPlace K},
      v.abv (discr K) = 1 → R ≤ Real.log v.resPrime.val →
      ∀ T : Test K A, seen v T →
      P.C.cost (T + ∑ j, a j) ≤ P.C.cost T + ε / Real.log v.resPrime.val from h ε hε
  refine Finset.sum_induction a (fun u => ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ {v : FinPlace K},
    v.abv (discr K) = 1 → R ≤ Real.log v.resPrime.val →
    ∀ T : Test K A, seen v T →
      P.C.cost (T + u) ≤ P.C.cost T + ε / Real.log v.resPrime.val) ?_ ?_ ?_
  · intro x y hx hy e he
    obtain ⟨R,hx⟩ := hx _ (half_pos he)
    obtain ⟨S,hy⟩ := hy _ (half_pos he)
    refine ⟨max R S,fun {v} hu hv T hT => ?_⟩
    have h₁ := hx hu ((le_max_left ..).trans hv) T hT
    have hh : seen v (T + x) := by
      intro j
      obtain ⟨m,D,hc,hw⟩ := hT j
      refine ⟨m,D,hc,fun L W z hz => ?_⟩
      rw [Test.read_add, World.sees_sup] at hz
      exact hw L W z hz.1
    have h₂ := hy hu ((le_max_right ..).trans hv) (T + x) hh
    rw [← add_assoc]
    linear_combination h₁ + h₂
  · intro e he
    refine ⟨0,fun {v} _ _ T _ => ?_⟩
    rw [add_zero]
    exact le_add_of_nonneg_right (div_nonneg he.le (prime_log_pos _).le)
  · intro j _ e he
    obtain ⟨R,hR⟩ := orbitIncrement184 (c j) P (hf j) (ht j) he
    refine ⟨R,fun {v} hu hv T hT => ?_⟩
    obtain ⟨m,D,hc,hw⟩ := hT j
    exact hR hu hv (ι := fun _ => Fin m) (D := D) hc T hw

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.orbitTotal184
