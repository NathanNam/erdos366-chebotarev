import SK254End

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


open WindowPrice Asymptotic
attribute [local instance] Cone.costs
variable {K : Type} [Field K] [NumberField K]
  {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)
  {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)

/-- Specialization of the bid estimate to live, unshifted cold sheets.
The zero in the last correction slot is the temperature parameter. -/
theorem ice258 (hs : S.Valid) (v : FinPlace K) (β : D → Fin (N+1) → ℝ) :
    Tracks (fun T => P.frozen 1 0 β true Z T -
      (show Asymptotic Z.U from P.baseline 1 T (Z.coldLab v) (fun k => Z.b k)))
      (P.cost (Z.coldLab v) 0 - P.correction v 0 β) := by
  have := bose
  have := profiles
  intro ε hε
  rw [P.frozen_eq _ _ _ _ _ hs v]
  filter_upwards [(WindowPrice.sensorFormula P).1 v 0 one_pos 0 β hε] with T ht
  have h (L : ScaledModel v 0) (b : L.I → ℝ)
      (hb : ∃ g > 0, ∀ k, L.b k = g * b k)
      (a : Gauss.Arena F L.B) (he : a.emb.comp e = L.emb)
      (ha : ∀ k, a.Generic (L.lab k).toPriceAt) :
      Near (P.bid 1 0 β true e L a b T - P.baseline 1 T L b)
        (P.cost L 0 - P.correction v 0 β) ε := by
    unfold Mux.bid
    simp_rw [PowerPrice.Rig.bid_eq _ (ha _)]
    exact ht true L b hb e a.emb he
      (fun k => PowerPrice.vars (P.Assign (b k)) a
        (PowerPrice.wt (P.score 1 T 0 β) (L.b k))) (fun k => PowerPrice.av_vars (ha k) _)
  exact h (Z.coldLab v) (fun k => Z.b k) ⟨1,one_pos,fun _ => (one_mul _).symm⟩
    S.arena rfl (fun k => S.generic_lab (Z.cold v k))

/-- Subtract two cold quotes on the very same laboratory and seed zoom.
The baseline and the protocol price cancel, leaving only slot weights. -/
theorem difference258 (hs : S.Valid) (v : FinPlace K) (β : D → Fin (N+1) → ℝ) :
    Tracks (fun T => P.frozen 1 0 β true Z T - P.frozen 1 0 0 true Z T)
      (-(∑ i, P.weight i * ∑ j, Sensor.prob (P.base i) j * β i j)) := by
  simpa [Mux.correction, Win.slope] using (ice258 Z P hs v β).diff (ice258 Z P hs v 0)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ice258
#print axioms Erdos366.Skeleton.Neutral.difference258
