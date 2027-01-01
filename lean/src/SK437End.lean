import SK429End
import OAI.NumberTheory.Beal.WindowProtocol.Quote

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


open Erdos366.Prices.Cut Gauss PowerPrice Asymptotic
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open WindowPrice
variable {K X J F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype X] [Nonempty X] {A : Env X} [Fintype J] {N : ℕ}
    (P : Mux K A J (Fin 2) N)
    {ι : K →+* F} {S : Gauss.System ι} (Z : Gauss.Zoom S) (v : FinPlace K)
    (κ M : ℝ) (C : Fin 2 → ℝ) (R : Fin 2 → Fin (N+1) → ℝ)
    (T : Fin N → ℝ)
set_option maxHeartbeats 19000000
set_option maxRecDepth 22000
local notation "L₀" => Z.coldLab v

theorem bid437 [Profiles] [Bose] [Costs] (e : K →+* F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H in atTop, ∀ (L : ScaledModel v 0) (b : L.I → ℝ),
      (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ a : Arena F L.B, a.emb.comp e = L.emb →
        (∀ k, a.Generic (L.lab k).toPriceAt) →
        Near (P.bid 1 0 0 true e L a b H - P.baseline 1 H L b)
          (P.cost L 0 - P.correction v 0 0) ε := by
  filter_upwards [(WindowPrice.sensorFormula P).1 v 0 one_pos 0 0 hε] with H hH
  intro L b hb a he ha
  unfold WindowPrice.Mux.bid
  simp_rw [Rig.bid_eq _ (ha _)]
  exact hH true L b hb e a.emb he
    (fun k => vars (P.Assign (b k)) a (wt (P.score 1 H 0 0) (L.b k)))
    (fun k => av_vars (ha k) _)

theorem ordinary437 [Profiles] [Bose] [Costs] (hs : S.Valid) :
    Tracks (fun H => P.frozen 1 0 0 true Z H -
      (show Asymptotic Z.U from P.baseline 1 H L₀ (fun j => Z.b j))) (P.cost L₀ 0) := by
  intro ε hε
  rw [P.frozen_eq _ _ _ _ _ hs v]
  filter_upwards [bid437 P v ι hε] with H hH
  have h := hH L₀ (fun j => Z.b j) ⟨1,one_pos,fun _ => (one_mul _).symm⟩
    S.arena rfl (fun j => S.generic_lab (Z.cold v j))
  have h0 : P.correction v 0 0 = 0 := by simp [WindowPrice.Mux.correction]
  rw [h0, sub_zero] at h
  exact h

theorem saving437 {I : Type} {U : Ultrafilter I} {x y z : Asymptotic U} {a b ε : ℝ}
    (h : x - z ≤ const U (a - b + ε/2))
    (hu : Near (y - z) a (ε/2)) :
    x - y ≤ const U (-b + ε) := by
  calc
    x - y = (x - z) - (y - z) := by abel
    _ ≤ const U (a - b + ε/2) - const U (a - ε/2) := sub_le_sub h hu.lower
    _ = const U (-b + ε) := by rw [← map_sub]; congr 1; ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bid437
#print axioms Erdos366.Skeleton.Neutral.ordinary437
#print axioms Erdos366.Skeleton.Neutral.saving437
