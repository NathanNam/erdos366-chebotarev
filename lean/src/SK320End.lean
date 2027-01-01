import SK314End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (i : S)

/-- If each label costs at most its target plus an arbitrarily
small error, the total lower bound controls every individual deficit. -/
theorem individual320 {I : Type} [Fintype I] (f : I → ℝ) (a ε s : ℝ) (hn : 0 ≤ s*ε)
    (h : ∀ i, f i ≤ s * (a + ε))
    (hp : 0 < (Fintype.card I : ℝ) * (s * (-a + ε)) + ∑ i, f i) (i : I) :
    s * (a - 2*(Fintype.card I : ℝ)*ε) ≤ f i := by
  have hi := Finset.single_le_sum (f := fun j => s*(a+ε) - f j)
    (fun j _ => sub_nonneg.mpr (h j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hi
  linarith only [hi,hp,hn]

/-- An upper test for an entire scalar block. Every label works on
every sufficiently late band, with no multiplier chosen by averaging. -/
theorem pool320 (hD : partition d D)
    (hu : ∀ ρ : ℝ, 1 < ρ → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      ∀ σ : Gal(E/ℚ), poleSum183 d D i σ (ρ^j) ρ ≤ ρ^j * (delta d (some i)+ε))
    {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop, ∀ σ : Gal(E/ℚ),
      atBand d T D (some i) σ η (Real.exp δ) j := by
  let N : ℝ := Fintype.card (Gal(E/ℚ))
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let ε := η/(4*N)
  have hε : 0 < ε := div_pos hη (by positivity)
  have he : 2 * N * ε = η/2 := by unfold ε; field_simp; norm_num
  obtain ⟨a,ha,h⟩ := pool248 d D i 0 hD hε
  refine ⟨a,ha,fun δ hδ => ?_⟩
  let ρ := Real.exp δ
  have hr : 1 < ρ := Real.one_lt_exp_iff.mpr hδ.1
  have he' : η/2 < η := by linarith
  have hh : ∀ᶠ j : ℕ in atTop, ∀ σ : Gal(E/ℚ),
      (ρ^j * (delta d (some i) - η/2) ≤ poleSum183 d D i σ (ρ^j) ρ) →
      atBand d T D (some i) σ η ρ j :=
    eventually_all.mpr fun σ => close248 d T D i σ hr he'
  filter_upwards [hu ρ hr ε hε,h δ hδ,hh] with j hj hp hclose
  intro σ
  apply hclose σ
  rw [mul_zero,← collapse248 d D i (pow_pos (zero_lt_one.trans hr) j) hr] at hp
  rw [← he]
  exact individual320 (fun τ => poleSum183 d D i τ (ρ^j) ρ) _ ε _ (mul_nonneg (pow_pos (zero_lt_one.trans hr) j).le hε.le) hj hp σ

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.individual320
#print axioms Erdos366.Skeleton.Neutral.pool320
