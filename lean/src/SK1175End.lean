import SK1175Uniform
import SK1175Signed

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


open Gauss Real
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {e : K →+* F} {A : Gauss.System e} (Z : Zoom A)
    {v : FinPlace K} {κ : ℝ}
    (f : ∀ j, A.Ω v (κ / Z.b j) → ℝ)


theorem means1175
    (h : ∀ z : ∀ j, A.Ω v (κ / Z.b j), ∃ B : ℝ, ∀ᶠ j in Z.U, |f j (z j)| ≤ B)
    (g : Z.Z v κ → ℝ) (d : ℝ)
    (hg : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in Z.U, |f j (Z.pr z j) - g z| ≤ d + ε) :
    Mean.Bdd g ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in Z.U,
      |A.mean v _ (f j) - Z.mean v κ g| ≤ d + ε := by
  obtain ⟨B,hB,hf⟩ := uniform1175 Z f h
  have hgb : Mean.Bdd g := by
    refine ⟨B + (d + 1), fun z => ?_⟩
    obtain ⟨j,hj,hz⟩ := (hf.and (hg z 1 one_pos)).exists
    rw [← abs_neg,neg_sub] at hz
    exact (abs_le.mpr (by
      have h₁ := abs_le.mp hz
      have h₂ := abs_le.mp (hj (Z.pr z j))
      constructor <;> linarith))
  refine ⟨hgb, fun ε hε => ?_⟩
  have hl := lower1175 Z f hB hf (fun z => g z - d) (hgb.sub (.const d)) (by
    intro z r hr
    filter_upwards [hg z r hr] with j hj
    linarith only [(abs_le.mp hj).1]) ε hε
  have hn : ∀ᶠ j in Z.U, ∀ x, |-(f j x)| ≤ B := by
    filter_upwards [hf] with j hj x
    exact (abs_neg _).le.trans (hj x)
  have hu := lower1175 Z (fun j x => -f j x) hB hn
    (fun z => -g z - d) (hgb.neg.sub (.const d)) (by
      intro z r hr
      filter_upwards [hg z r hr] with j hj
      linarith only [(abs_le.mp hj).2]) ε hε
  filter_upwards [hl,hu] with j hj hk
  simp only [Mean.sub,Mean.const,Mean.neg] at hj hk
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem limit1175
    (h : ∀ z : ∀ j, A.Ω v (κ / Z.b j), ∃ B : ℝ, ∀ᶠ j in Z.U, |f j (z j)| ≤ B)
    (g : Z.Z v κ → ℝ)
    (hg : ∀ z, Tendsto (fun j => f j (Z.pr z j)) Z.U (𝓝 (g z))) :
    Mean.Bdd g ∧ Tendsto (fun j => A.mean v _ (f j)) Z.U (𝓝 (Z.mean v κ g)) := by
  obtain ⟨hb,hm⟩ := means1175 Z f h g 0 (by
    intro z ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hg z) ε hε] with j hj
    rw [zero_add]
    exact (Real.dist_eq _ _).symm.le.trans hj.le)
  refine ⟨hb, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hm (ε/2) (half_pos hε)] with j hj
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hj (by linarith)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.means1175
#print axioms Erdos366.Skeleton.Neutral.limit1175
