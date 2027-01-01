import SK289Quote
import OAI.NumberTheory.Beal.Sensor.Account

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


open WindowPrice Sensor Profile Asymptotic
open OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open OAI.NumberTheory.Beal.ProbeCalculus.World
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : WindowPrice.Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : WindowPrice.Mux.Schedule P v κ} {T : ℝ}


set_option maxHeartbeats 8700000
set_option maxRecDepth 14000

open WindowPrice.Mux

omit [NumberField K]

theorem tap424 (S : P.Schedule v κ) (i l : D) (j : Fin N)
    (hs : P.start i < P.start l + 1) :
    ∀ᶠ T in atTop,
      P.level S.h T ⟨i,j.succ,P.core i⟩ ≤ S.raiseBy T (P.page l j) ∧
      P.level S.h T ⟨i,j.succ,P.core i⟩ ≤ P.level S.h T ⟨l,j.castSucc,P.core l⟩ := by
  let t : ℝ := Fin.lastCases 0 (P.top i) j.succ
  let d := (P.start l + 1 - P.start i) * S.h
  have hd : 0 < d := mul_pos (sub_pos.mpr hs) S.pos
  filter_upwards [eventually_ge_atTop (max t (t - P.top l j) / d)] with T hT
  obtain ⟨ha,hb⟩ := max_le_iff.mp ((div_le_iff₀ hd).mp hT)
  have he (u : D) (k : Fin (N+1)) : P.level S.h T ⟨u,k,P.core u⟩ =
      (P.start u - k.val) * (S.h*T) + Fin.lastCases 0 (P.top u) k := by
    simp only [level, core, ite_true]
  rw [he,he,Schedule.raiseBy,P.page_off,Fin.lastCases_castSucc,Fin.val_succ,
    Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  dsimp [d,t] at ha hb
  constructor <;> linarith only [ha,hb]

theorem taps424 [Finite D] (S : P.Schedule v κ) :
    ∀ᶠ T in atTop, ∀ (i l : D) (_ : P.start i < P.start l + 1) (j : Fin N),
      P.level S.h T ⟨i,j.succ,P.core i⟩ ≤ S.raiseBy T (P.page l j) ∧
      P.level S.h T ⟨i,j.succ,P.core i⟩ ≤ P.level S.h T ⟨l,j.castSucc,P.core l⟩ := by
  exact eventually_all.mpr fun i => eventually_all.mpr fun l =>
    eventually_all.mpr fun hs => eventually_all.mpr fun j => tap424 S i l j hs

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tap424
#print axioms Erdos366.Skeleton.Neutral.taps424
