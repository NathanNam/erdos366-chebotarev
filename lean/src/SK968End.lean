import SK967End
import SK962End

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


open Real Sensor Profile Finset Asymptotic
variable {N : ℕ} {θ S F B H : ℝ}
set_option maxHeartbeats 7000000
set_option maxRecDepth 33000
variable {D : Type} [Fintype D] (l : Fin (N+1) → D → ℝ) {R r₀ C : ℝ}

theorem uniform968 (h₀ : 0 < r₀) (hb : 0 ≤ B) (hR : R ≤ B*r₀)
    (hl : ∀ k i, 2*r₀ ≤ l k i) :
    ∀ᶠ S : ℝ in atTop, 2*(4*B) < S ∧
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ B*r₀) →
    ∀ θ H : ℝ, θ + S ≤ H → 2*θ + B ≤ H →
    let w := coeff962 l δ (drop967 θ S H)
    (∀ i, H*r₀ ≤ w 0 i) ∧
    (∀ k : Fin N, ∀ i, R < w k.succ i) ∧
    (∀ k : Fin N, ∀ i j, l k.succ i < l k.succ j →
      w k.succ i + R * ((Fintype.card D : ℝ) + 1) ≤ w k.succ j) := by
  have eg : ∀ᶠ S : ℝ in atTop, ∀ k : Fin N, ∀ i j, l k.succ i < l k.succ j →
      2*(B*r₀) + R * ((Fintype.card D : ℝ) + 1) ≤ S*(l k.succ j - l k.succ i) := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : l k.succ i < l k.succ j
    · filter_upwards [eventually_ge_atTop ((2*(B*r₀) +
        R * ((Fintype.card D : ℝ) + 1))/(l k.succ j - l k.succ i))] with S h _
      exact (div_le_iff₀ (sub_pos.mpr e)).mp h
    exact .of_forall fun _ he => (e he).elim
  filter_upwards [eg,eventually_gt_atTop (2*(4*B))] with S g hs
  have hp : 0 < S := lt_of_le_of_lt (by positivity) hs
  refine ⟨hs,?_⟩
  intro δ hd θ H he hh w
  constructor
  · intro i
    have hv : 0 ≤ H-θ := by linarith only [he,hp]
    dsimp only [w,coeff962]
    rw [first967]
    linarith only [mul_le_mul_of_nonneg_left (hl 0 i) hv,
      mul_le_mul_of_nonneg_right hh h₀.le,(abs_le.mp (hd 0 i)).1]
  constructor
  · intro k i
    dsimp only [w,coeff962]
    rw [step967]
    linarith only [mul_lt_mul_of_pos_right hs h₀, mul_le_mul_of_nonneg_left (hl k.succ i) hp.le,
      (abs_le.mp (hd k.succ i)).1,hR, mul_nonneg hb h₀.le]
  intro k i j hij
  dsimp only [w,coeff962]
  rw [step967]
  linarith only [g k i j hij,(abs_le.mp (hd k.succ i)).2,(abs_le.mp (hd k.succ j)).1]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniform968
