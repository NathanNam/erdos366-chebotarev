import SK362End
import SK359End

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component
open Finset
set_option maxHeartbeats 1400000
variable (U : S → S → Prop) (w : S → S → ℕ)
  {q : P → Profile (Aut E)} {f : S → Profile (Aut E)} (F : Global366.SlotEnergy.Component.Plan x y n q f)
  (g : Aut E) (u : ℝ) (hu : 0 < u) (b : ℕ) (hb : 0 < b)

omit [IsGalois ℚ E] [NumberField E] in
theorem vanish363 (C : Option S → ℕ) (hc : ∀ a d, U a d → C (some a) = C (some d))
    (z : Coord n S → E) (p : ℕ) (hz : ∀ j, p < C (block j) → z j = 0)
    (i : Coord n S) (hi : p < C (block i)) : mix354 U w z i = 0 := by
  cases i with
  | inl t => exact hz _ hi
  | inr t =>
    change (∑ j, (w t j:E) * (if U t j then z (.inr j) else 0)) = 0
    apply sum_eq_zero
    intro j _
    split
    · next h =>
      have he : p < C (some j) := lt_of_lt_of_eq hi (hc t j h)
      rw [hz (.inr j) he,mul_zero]
    · exact mul_zero _

include hu hb in
omit [IsGalois ℚ E] in
theorem support363 (o : Coord n S → ℕ)
    (e : {i // b ≤ o i} ≃ {i // b ≤ finalOrders f n g u i})
    (C : Option S → ℕ) (hc : ∀ a d, U a d → C (some a) = C (some d))
    (hr : ∀ a d, C a < C d → F.r a < F.r d)
    (he : ∀ i, C (block (e i).val) = C (block i.val))
    (i : {i // b ≤ o i}) (t : Coord n S) (h : C (block i.val) < C (block t)) :
    reRows362 U w F g u b o e i t = 0 := by
  refine vanish363 U w C hc (F.rows.finalRows g u (e i).val) _ ?_ t h
  intro a ha
  exact F.form.later g u hu (e i).val (hb.trans_le (e i).property) a
    (hr _ _ ((he i).trans_lt ha))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.vanish363
#print axioms Erdos366.Skeleton.Neutral.support363
