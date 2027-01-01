import SK179Basis
import SK149Delta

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
theorem unitBand183 {η ρ : ℝ} (h : delta d (some i) ≤ η) (hr : 0 ≤ ρ) (j : ℕ) :
    atBand d T D (some i) σ η ρ j := by
  obtain ⟨b,hb⟩ : ∃ b : Module.Basis (Idx n (some i)) E (Idx n (some i) → E),
      ∀ l, b l = fun _ => (1:E) :=
    startBasis179 (fun (_ _ : Fin 1) => (1:E)) (fun r =>
    ⟨one_ne_zero,fun l hl => (hl.ne (Subsingleton.elim l r)).elim⟩)
  refine ⟨b,fun a => ?_⟩
  rw [hb a]
  refine ⟨?_,?_⟩
  · intro p v
    dsimp only [localRows]
    refine ⟨?_,?_,?_⟩
    · rintro ⟨k,hk⟩
      exact (hk (by simp [weight])).elim
    · intro m _
      refine ⟨fun _ => 0, fun _ => by simp, ?_⟩
      intro l
      simp
    · intros
      simp
  · intro τ l
    simp only [map_one,norm_one]
    exact Real.one_le_exp_iff.mpr (mul_nonneg (pow_nonneg hr _) (by linarith))

omit [IsGalois ℚ E] in
theorem unitRows183 {η : ℝ} (h : delta d (some i) ≤ η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, ∃ gap : ℕ,
      ∀ᶠ j : ℕ in atTop, ∃ r ∈ Set.Icc j (j+gap), 0 < r ∧
        atBand d T D (some i) σ η (Real.exp δ) r := by
  refine ⟨1,one_pos,fun δ _ => ⟨0,?_⟩⟩
  filter_upwards [eventually_gt_atTop 0] with j hj
  exact ⟨j,⟨le_rfl,le_rfl⟩,hj,unitBand183 d T D i σ h (Real.exp_pos δ).le j⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unitBand183
#print axioms Erdos366.Skeleton.Neutral.unitRows183
