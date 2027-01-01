import BE78Shape

namespace Erdos366.ForestGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
variable {α β δ V : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B C J : Sector} {v : V} {d : β → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : β → ℝ} {tag : β → Sector} {l r : Tree β δ}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}

variable [Fintype β]

theorem budget_for (ho : Situated I r) (cap : Limits r c k K D ε ρ)
    (hlen : ∀ b, (d b v:ℝ) = c b*K)
    (p : (layout k (fun b => d b v) r).key)
    (hp : let L := layout k (fun b => d b v) r
          p ∈ offTerms L.deg L.ok k L.rows)
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z) :
    GateExpansion.bill h k K s ≤
      treeLevel (temperatures c ((layout k (fun b => d b v) r).tally p) s K D) r := by
  let L := layout k (fun b => d b v) r
  have he : L.deg p < k ∨ L.deg p = k ∧ L.ok p = false := by
    simpa using (List.mem_filter.mp hp).2
  have le : L.deg p ≤ k := he.elim (fun a => a.le) (fun b => b.1.le)
  have ei : L.deg p = ∑ i, L.tally p i := index_total k _ r p
  have bd : Budget r c (L.tally p) k K D ε ρ := by
    refine ⟨cap.length,cap.bounded,cap.positive,cap.position,ei.ge.trans le,cap.error,cap.small,?_⟩
    rcases he with l|⟨_,a⟩
    · exact Or.inl ⟨ei.ge.trans_lt l,cap.lower⟩
    · have ex : ¬ ∀ b, L.tally p b < d b v := by
        intro h
        have z : L.ok p = true := independent_of_tally k _ r p h
        rw [a] at z
        contradiction
      obtain ⟨i,b⟩ := not_forall.mp ex
      exact Or.inr ⟨i,(hlen i).ge.trans (Nat.cast_le.mpr (le_of_not_gt b)),cap.higher i⟩
  obtain ⟨w,a,eq⟩ := (route_min ho (temperatures c (L.tally p) s K D)).1
  change _ ≤ treeLevel (temperatures c (L.tally p) s K D) r
  rw [← eq]
  unfold temperatures
  rw [route_translate a]
  have m := margin (hz.trans hs) (within_budget ho a bd)
  unfold GateExpansion.bill
  linarith only [m,eh,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ep)]

end
end Erdos366.ForestGate
