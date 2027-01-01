import BE78Independent
import BE78Result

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
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Δ : Ctx T Q} {j : ∀ i, Q i → P i}
    {A : V → Type} {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
    {z : ∀ i, P i → R i} {w : ℕ → ∀ i, P i → F i}
variable [Fintype β] [Fintype V] [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]

/-- The two readings may come from independently chosen persistent
representatives. A new comparison array is built only after extending. -/
theorem arbitrary_readings {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop)
    (ext : (warm T tag A d |s| s).Ext Γ e)
    (hz : 0 ≤ Z) (hs : Z ≤ s) (ep : ε ≤ ρ) (eh : h ≤ (ρ-ε)*Z)
    (ho : Situated I r) (lab : labels tag r) (cap : Limits r c k K D ε ρ)
    (hd : ∀ b u, (d b u:ℝ) ≤ D) (hlen : ∀ b, (d b v:ℝ) = c b*K)
    (one : localLift f v)
    (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i r, q i r = 0 ↔ t i ∣ r)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0)
    (alt : Reads Γ I k (fun b => d b v) t q (feedDigits f e) r z w) :
    EqualPrice Γ (ticket T z (GateExpansion.bill h k K s))
      (ticket T (w k) (GateExpansion.bill h k K s)) := by
  intro Q _ _ Δ j ex
  let H := GateExpansion.bill h k K s
  obtain ⟨Q',_,_,Λ,l,_,y',p,_,b⟩ := build hc ho lab (ext.trans ex) k (fun b => d b v) f
  have a := (ext.trans ex).trans (extends_free p)
  have pr := equal_after_correction
    (pay a hz hs ep eh ho lab cap hd hlen one sur md last zero b) Λ.ext_refl
  obtain ⟨cr,cf⟩ := reading_change a ho lab
    (reads_pull alt (ex.trans (extends_free p))) (recover ho t q b)
  have left := preserved p (ticket T (fun i => z i ∘ j i) H)
  have right := preserved p (ticket T (fun i => w k i ∘ j i) H)
  exact left.symm.trans ((tap_price (cr.2.2 H) (le_refl H)).trans (pr.trans
    ((tap_price ((cf k le_rfl).2.2 H) (le_refl H)).symm.trans right)))

end
end Erdos366.ForestGate
