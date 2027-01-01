import BE78Temp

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

/-- A coordinate uses one digit per occurrence. Its temperature is valid
even if each label is charged MORE than the sum of its indices. -/
theorem coordinate {m : β → ℕ} {y : Sheet P R (layout k m r)}
    (ext : (warm T tag A d |s| s).Ext Γ e) (hs : 0 ≤ s)
    (hc : ∀ i, 0 < c i) (hk : 0 < K) (hu : K ≤ D)
    (hd : ∀ b u, (d b u:ℝ) ≤ D) (hlen : ∀ b, (d b v:ℝ) = c b*K)
    (one : localLift f v) (ho : Situated I r) (lab : labels tag r)
    (h : Built Γ I k m (feedDigits f e) r y) (p : (layout k m r).key)
    (n : β → ℕ) (le : ∀ a, (layout k m r).tally p a ≤ n a) :
    (canonical Γ).Has
      (Probe.tap (up (treeLevel (temperatures c n s K D) r)) : Probe T (rootSector r) R)
      (port Γ (fun i x => y i x p)) := by
  induction r with
  | leaf B b =>
    obtain rfl := (show B = tag b from lab)
    change y = table k m (feedDigits f e) b at h
    subst y
    have e' : p.val ≤ n b := by simpa [layout,leafGrid] using le b
    exact tip_heat ext hs hc hk hu hd hlen one b p.val n e'
  | node J g l r il ir =>
    obtain ⟨x,z,a,b,hf⟩ := h
    have left := il ho.2.2.1 lab.1 a p.1 (fun i => (Nat.le_add_right ..).trans (le i))
    have right := ir ho.2.2.2 lab.2 b p.2 (fun i => (Nat.le_add_left ..).trans (le i))
    let π : ∀ i, ((layout k m (.node J g l r)).key → R i) →+ R i :=
      fun _ => ⟨⟨fun w => w p,rfl⟩,fun _ _ => rfl⟩
    exact (lemma_6_10 ho.2.1 (ambient ho.2.2.1) (ambient ho.2.2.2) ho.1
      (fun _ => AddMonoidHom.mul) left right).2.1 _
        (map_fragment ho.1 π (hf.2 Γ.ext_refl))

end
end Erdos366.ForestGate
