import SK967End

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
variable {D : Type} {C : ℝ}

theorem scales969 (C B : ℝ) (hf : 0 ≤ F) (hb : F ≤ B) (N : ℕ) :
    ∀ᶠ S : ℝ in atTop, ∀ θ H : ℝ, (N:ℝ)*S + F ≤ θ → θ ≤ C*S →
      S^2 - C*S ≤ H → 0 ≤ H ∧ θ + S ≤ H ∧ 2*θ+B ≤ H := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (3*C+B+2),
    eventually_ge_atTop (2*C+1)] with S hs h t θ H hl hu he
  have hp : 0 ≤ S := by linarith only [hs]
  have hz : 0 ≤ θ := (add_nonneg (mul_nonneg (by positivity) hp) hf).trans hl
  have h₁ : θ+S ≤ H := by linarith only [hu,he,mul_le_mul_of_nonneg_right t hp]
  refine ⟨(add_nonneg hz hp).trans h₁,h₁,?_⟩
  linarith only [hu,he,mul_le_mul_of_nonneg_right h hp,
    mul_le_mul_of_nonneg_left hs (hf.trans hb),hp]

theorem shift969 (hf : 0 ≤ F) (hc : 0 ≤ C) (hs : 1 ≤ S)
    {t : ℝ} (ht : t ≤ C*S) (N : ℕ) :
    let θ := (N:ℝ)*S + F
    θ ≤ (C+N+F)*S ∧ S^2 - (C+N+F)*S ≤ S^2-t+θ ∧
    (∀ k : Fin (N+1), clock967 θ S k = clock967 t S k + (θ-t)) ∧
    (∀ k : Fin (N+1), drop967 θ S (S^2-t+θ) k = drop967 t S (S^2) k) := by
  intro θ
  have hp : 0 ≤ S := by linarith only [hs]
  have hn : 0 ≤ (N:ℝ)*S := by positivity
  have h₁ : 0 ≤ θ := add_nonneg hn hf
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [θ]
    linarith only [mul_le_mul_of_nonneg_left hs hf,mul_nonneg hc hp]
  · linarith only [ht,hn,h₁,mul_nonneg hf hp]
  · intro k
    unfold clock967
    ring
  intro k
  cases k using Fin.cases with
  | zero => rw [first967,first967]; ring
  | succ j => rw [step967,step967]

theorem tops969 (h : Fin N → D → ℝ) (hf : 0 ≤ F)
    (hu : ∀ k i, h k i ≤ clock967 θ S k.castSucc + (B-F)) :
    ∀ k i, h k i ≤ bed967 θ S F k.castSucc+B := by
  intro k i
  unfold bed967
  split <;> linarith only [hf,hu k i]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scales969
#print axioms Erdos366.Skeleton.Neutral.shift969
#print axioms Erdos366.Skeleton.Neutral.tops969
