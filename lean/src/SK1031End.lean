import SK1029End
import SK1024End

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


open Finset Real Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs
open ProbeCalculus.Internal.Ctx
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X T : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {A : ∀ j, Env (X j)} {Γ : ProbeCalculus.Internal.Ctx C T} {p : ∀ j, T j → X j}
set_option maxHeartbeats 10200000
set_option maxRecDepth 47000

theorem evaluation1031 (hx : Γ.Assigns A p) (W : Read C A) {t : ℝ} (ht : 0 ≤ t) :
    (Γ.shift (fun _ => up t)).eval (W.raise t) p = Γ.eval W p := by
  let Δ := Γ.shift (fun _ => up t)
  let R : ProbeCalculus.Internal.Read C A := W
  let s : ι → Plane := fun _ => up t
  have hf : Δ.At s p := by
    dsimp only [Δ,s]
    rw [at_shift, sub_self]
    exact hx.2
  have hy : Δ.Assigns A p := ⟨hx.1,hf.cool (.of_forall fun _ _ => by simp [s,ht])⟩
  have hz : (Δ.more (fun i => Body.tap (C.lab i) (up t) (p i))).Assigns A p := hy.ext (Δ.more_ext (fun i => Body.tap (C.lab i) (up t) (p i)))
  change Δ.eval (R.raise t) p = Γ.eval R p
  rw [ProbeCalculus.Internal.Read.raise,
    (ProbeCalculus.Internal.Read.realizes_tap ..).eval_sup hy,
    ProbeCalculus.Internal.Read.realizes_tap _ _ hy]
  simp only [Body.comap_tap, Function.id_comp]
  rw [Free.price hf,sub_self,zero_add,eval_mk hz,Free.charge hf]
  exact Γ.inc_shift R.rep.P (fun i z => R.rep.f i (p i z)) s

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.evaluation1031
