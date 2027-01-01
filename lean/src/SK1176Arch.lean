import SK1176Active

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


open Real Finset Gauss PowerPrice
open scoped BigOperators RealInnerProductSpace
set_option maxHeartbeats 5100000
set_option maxRecDepth 42000

variable {K A X S : Type} {ι : S → Type} [Field K] [Field A]

variable (M : S → Prop)

variable [∀ s, Fintype (ι s)] (R : Rig A X ι)

section Single

variable (σ : A →+* ℂ) {ρ : ∀ s, ι s → ℝ} {m : S → ℝ} {α b : ℝ}
  {z : Var X ι → ℂ} (hz : ∀ j, ‖z j‖ = exp (mixedRadius1176 M ρ m α b j))
include hz

theorem passive1176 [Fintype S] [Finite X] [Nonempty X] (d : Var X ι → Bool) (x : X)
    (s : S) (hs : ¬M s) (k : Fin (Nat.card X))
    (h : ∑ i, exp (ρ s i) * ‖σ (R.coeff s i x)‖ ≤ 1) :
    ‖MvPolynomial.eval₂Hom σ (signedP1158 z d) (R.trial.coeff s k x)‖ ≤ exp 0 := by
  have hr (i : Var X ι) : ‖signedP1158 z d i‖ = exp (mixedRadius1176 M ρ m α b i) := by
    unfold signedP1158
    split <;> simp only [norm_neg,hz]
  have hu : ‖PowerPrice.mark (signedP1158 z d) s k‖ = 1 := by
    unfold PowerPrice.mark
    split
    · exact norm_one
    rw [hr]
    simp [mixedRadius1176,PowerPrice.extend,masked1172,hs]
  rw [R.trial_eval,norm_mul,hu,one_mul,norm_pow,exp_zero]
  apply pow_le_one₀ (norm_nonneg _)
  unfold Rig.signal
  refine (norm_sum_le _ _).trans (le_trans ?_ h)
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,sig,hr]
  simp [mixedRadius1176,PowerPrice.extend,hs]
end Single

theorem mixedArch1176 [Fintype S] [Fintype X] [Nonempty X]
    [Fintype (Var X ι → Bool)] (e : K →+* A) (α b : ℝ)
    (ρ : (K →+* ℂ) → ∀ s, ι s → ℝ) (m : S → ℝ) (B : S → ℝ)
    (hb : 0 < b) (hm : ∀ s, M s → 0 < m s)
    (hB : ∀ (σ : A →+* ℂ) s, M s → ∑ i, exp (2 * ρ (σ.comp e) s i) *
      (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B s)
    (hR : ∀ (σ : A →+* ℂ) s, ¬M s → ∀ x,
       ∑ i, exp (ρ (σ.comp e) s i) * ‖σ (R.coeff s i x)‖ ≤ 1) :
    R.trial.Arch e (fun σ => mixedRadius1176 M (ρ σ) m α b)
      (fun _ => ∑ s, if M s then b * (m s / 2 * B s) else 0) id := by
  intro σ z hz
  refine ⟨fun d x => ∑ s, if M s then b * (m s * exp (-2*α)) / 2 *
    ‖R.signal σ (sig (signedP1158 z d)) s x‖ ^ 2 else 0, ?_, ?_⟩
  · intro d x k
    rw [exp_sum]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun s _ => ?_)
    split
    · rename_i hs
      exact entry1176 M R σ hz d x s hs (k s) hb (hm s hs)
    · rename_i hs
      exact passive1176 M R σ hz d x s hs (k s) (hR σ s hs x)
  · simp_rw [expect_sum_comm]
    refine sum_le_sum fun s _ => ?_
    by_cases hs : M s
    · simp only [hs,↓reduceIte]
      exact average1176 M R σ hz s hs hb (hm s hs) (hB σ s hs)
    · simp [hs]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.passive1176
#print axioms Erdos366.Skeleton.Neutral.mixedArch1176
