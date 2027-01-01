import SK144Defect
import OAI.NumberTheory.Beal.ProbeCalculus.ReadBridge

namespace Erdos366.Register.Supply
open scoped Classical
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus (Series)
open OAI.NumberTheory.Beal.ProbeCalculus.Internal
attribute [local instance] Cone.costs
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7600

/-- The attained defect formula, directly at the index of the reading.
The first three conjuncts give the attaining port, including its typing. -/
theorem defectMaximum {ι : Type} {u : Ultrafilter ι} (L : Series u) : maximumAt L := by
  intro X _ _ I F G
  refine ⟨F.typed_port I, F.supplies_port I, (Probe.defect_mk I G F).symm, ?_⟩
  intro C _ _ Γ f ht hs
  exact Ctx.inc_le_defect ht hs

theorem prices413 : p4_13 := fun L => defectMaximum L
example : p4_13 := prices413

/-- Pass the universal part of the same maximum to the cost of readings.
This specializes the upstream ReadBridge proof to the registered maximum. -/
theorem readDefect {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {A : ∀ i, Env (X i)} {I : Sector} {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (P Q : Probe L I Y) :
    (P.read f : Read L A).UB (Q.read f) (P.defect Q) := by
  intro D _ _ Γ x hx
  rw [Probe.read, Probe.read, Ctx.eval_mk hx, Ctx.eval_mk hx]
  apply Ctx.charge_le_add hx
  intro D' _ _ Δ y hy hq
  have k := (defectMaximum L Y I Q.rep P.rep).2.2.2 D' Δ _ (hy.typed hf) hq
  rw [Probe.mk_rep, Probe.mk_rep] at k
  exact k

end Erdos366.Register.Supply
#print axioms Erdos366.Register.Supply.defectMaximum
#print axioms Erdos366.Register.Supply.prices413
#print axioms Erdos366.Register.Supply.readDefect
