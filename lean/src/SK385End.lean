import SK385Account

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


open PowerPrice Finset
variable {K X J I : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J I N) (b : ℝ)

theorem path385 (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    (i : I) (j : Fin (N+1)) :
    ∑ l ∈ route290 P b (.inl ⟨i,j,none⟩), shift384 P b C R T l =
      before385 (targets384 C R T i) j := by
  rw [route290,prefix290,sum_map]
  rfl

theorem price385 (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    (i : I) (hR : ∀ j, 0 < R i j) (hT : ∀ j, 0 < T j) :
    let B := P.base i
    let w := P.weight i
    w * (∑ j : Fin (N+1), Sensor.prob B j *
      (∑ l ∈ route290 P b (.inl ⟨i,j,none⟩), shift384 P b C R T l)) =
      w*C i - (∑ j : Fin (N+1), (w*Sensor.prob B j)*Real.log (R i j)) +
        (∑ j : Fin N, (w*Sensor.ratio B ^ j.succ.val)*Real.log (T j)) := by
  intro B w
  rw [Finset.mul_sum]
  simp only [path385,← mul_assoc]
  let W : Fin (N+1) → ℝ := fun j => w * Sensor.ratio B ^ j.val
  have h0 : W 0 = w := by simp [W]
  have hl : w*Sensor.prob B (Fin.last N) = W (Fin.last N) := by simp [W,Sensor.prob]
  have hm (j : Fin N) : w*Sensor.prob B j.castSucc = W j.castSucc - W j.succ := by
    simp only [Sensor.prob,W,ite_eq_right (Fin.castSucc_ne_last j),Fin.val_castSucc,Fin.val_succ,pow_succ]
    ring
  have h := account385 W (fun j => w*Sensor.prob B j) C R T i hl hm hR hT
  rw [h0] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.path385
#print axioms Erdos366.Skeleton.Neutral.price385
