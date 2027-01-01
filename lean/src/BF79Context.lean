import BC78Attach

namespace Erdos366.FreshGate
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
open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.GateExpansion
open Erdos366.BaseChange
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {l : ∀ i, Q i → P i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h : ℝ}

def raw (p : Probe T I G) : Raw T G := Internal.Probe.rep p

theorem realize {p : Probe T I G} (t : Γ.Typed I x) :
    (canonical Γ).Has p (port Γ x) ↔ Γ.Supplies (raw p) x := by
  exact Internal.World.has_iff.trans
    ((and_iff_right (Internal.World.generic_typed (Γ := Γ) (x := x) t)).trans
      (Internal.World.generic_supplies (Γ := Γ) (x := x)))

theorem price_read (T : Series u) (A : ∀ i, Env (P i)) (p : Probe T I G)
    (f : ∀ i, P i → G i) (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (p.read f : Read T A).cost = (Ctx.base T A).inc (raw p) f := by
  have e := Internal.Probe.read_mk (L := T) (raw p) hf
  unfold raw at e
  rw [Internal.Probe.mk_rep (L := T) (I := I) (X := G) p] at e
  rw [Read.cost,Probe.read,e,Internal.Read.cost,Ctx.eval_mk (Ctx.assigns_base ..)]
  rfl

omit [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)] in
theorem base_floor (T : Series u) (A : ∀ i, Env (P i))
    (hf : ∀ᶠ i in u, (A i).Typed I (x i)) : Floor (Ctx.base T A) I x := by
  have e := Ctx.assigns_base T A
  exact ⟨e.typed hf,e.2.map x⟩

end
end Erdos366.FreshGate
