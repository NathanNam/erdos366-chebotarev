import SK386Chain
import SK385End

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


open Finset PowerPrice
variable {K X J I : Type} [Field K] {E₀ : Env X} {N : ℕ}
  (P : WindowPrice.Mux K E₀ J I N) (b α : ℝ)

theorem exact386 (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T A d y : Fin N → ℝ)
    (i : I) (hA : ∀ j, 0 < A j) (hd : ∀ j, 0 < d j) (hy : ∀ j, 0 < y j) :
    let W := P.weight i
    let B := P.base i
    let w := fun j : Fin (N+1) => W * Sensor.ratio B ^ j.val
    let m := fun j : Fin (N+1) => W * Sensor.prob B j
    C i = -Real.log (W*Real.exp (-2*α))/2 →
    (∀ j : Fin N, R i j.castSucc = y j / Real.sqrt (m j.castSucc * A j)) →
    R i (Fin.last N) = 1/Real.sqrt (w (Fin.last N)) →
    (∀ j, T j = Real.sqrt (d j)) →
    W/2 +
      (∑ j : Fin N, (m j.castSucc*Real.log (A j)+w j.succ*Real.log (d j))/2) -
      W * (∑ j : Fin (N+1), Sensor.prob B j *
        (∑ l ∈ route290 P b (.inl ⟨i,j,none⟩), shift384 P b C R T l)) +
      W * PowerPrice.lossRate α =
      (∑ j : Fin N, (rawOne (w j.succ,w j.castSucc)/2 + m j.castSucc * Real.log (y j))) +
        W*Real.exp (-2*α)/2 + w (Fin.last N)*(1-Real.eulerMascheroniConstant)/2 := by
  intro W B w m hC hr hf ht
  have hp : 0 < W := P.weight_pos i
  have hw (j) : 0 < w j := mul_pos hp (pow_pos (Sensor.ratio_pos B) _)
  have hm (j) : 0 < m j := mul_pos hp (Sensor.prob_pos B _)
  have hl : m (Fin.last N) = w (Fin.last N) := by simp [m,w,Sensor.prob]
  have he (j : Fin N) : m j.castSucc = w j.castSucc - w j.succ := by
    simp only [w,m,Sensor.prob,ite_eq_right (Fin.castSucc_ne_last j),Fin.val_castSucc,Fin.val_succ,pow_succ]
    ring
  have hR (j) : 0 < R i j := by
    induction j using Fin.lastCases with
    | last => rw [hf]; exact one_div_pos.mpr (Real.sqrt_pos.mpr (hw _))
    | cast j => rw [hr]; exact div_pos (hy _) (Real.sqrt_pos.mpr (mul_pos (hm _) (hA _)))
  have hT (j) : 0 < T j := by rw [ht]; exact Real.sqrt_pos.mpr (hd _)
  have h0 : w 0 = W := by simp [w]
  have h := chain386 w m (R i) T A d y α hw hm hl he hA hd hy hr hf ht
  rw [h0,← hC] at h
  have hp' := price385 P b C R T i hR hT
  dsimp only at hp'
  unfold W B
  rw [hp']
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exact386
