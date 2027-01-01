import BI78Bill
import BI78Estimate

namespace Erdos366.VectorGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
open Erdos366.FreshGate (ambient)
variable {V : Type} {F : V → Type} [∀ v, Field (F v)] [∀ v, Finite (F v)]
    {J : Sector} {n : V → ℕ} {S : Shape} {d h : ℝ}
    {t : ∀ v, Layout ambient J (n v)}
    {z : ∀ v, Input T (F v) J (n v)}

/-- The local trees have the same shape and offset. Neither their fields
nor their coefficient counts are required to coincide. -/
def Realized (S : Shape) (d : ℝ) (z : ∀ v, Input T (F v) J (n v)) :=
  ∀ v, ∃ t : Layout ambient J (n v), shape (plan t) = S ∧ Directed d t ∧
    Built T (F v) t (z v)

theorem build_all (F : V → Type) [∀ v, Field (F v)] [∀ v, Finite (F v)]
    (cv : ∀ v, Convolution T S d J (n v)) :
    ∃ z : ∀ v, Input T (F v) J (n v), Realized S d z := by
  choose t a b using fun v => (cv v).1
  choose z e using fun v => ((cv v).2 (t v) (a v) (b v)).2 (F v) |>.1
  exact ⟨z,fun v => ⟨t v,a v,b v,e v⟩⟩

theorem place_bounds (cv : ∀ v, Convolution T S d J (n v))
    (hc : 0 ≤ constant (reach (levels S)) (levels S))
    (rz : Realized S d z) {m : ℝ} (hm : 0 < m) (hn : ∀ v, m ≤ n v)
    (hh : 0 ≤ h) (v : V) :
    ∃ y, charge (z v).ctx (z v).val h = Asymptotic.const u y ∧
      h * J.mass * (1-rate S d m) * ((n v:ℝ)*Real.log (Nat.card (F v))) ≤ y ∧
      y ≤ h * J.mass * ((n v:ℝ)*Real.log (Nat.card (F v))) := by
  obtain ⟨t,a,b,e⟩ := rz v
  obtain ⟨y,q,l,_,r⟩ := (((cv v).2 t a b).2 (F v)).2 (z v) e h hh
  have f : 0 ≤ Real.log (Nat.card (F v)) :=
    Real.log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
  exact ⟨y,q,convert hm (hn v) hh J.mass_pos.le f hc l r⟩

end
end Erdos366.VectorGate
