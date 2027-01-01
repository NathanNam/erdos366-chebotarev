import SK1010End
import OAI.NumberTheory.Beal.ProbeCalculus.ReadRaise
import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction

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
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000

open ProbeCalculus.Internal.Ctx

theorem context1011 {R : ProbeCalculus.Internal.Read C A} {b : ∀ j, Body (C.lab j) (X j)}
    (hr : R.Realizes b) (g : ℝ) :
    (R.raise g).Realizes (fun j => (Body.tap (C.lab j) 0 id + b j).shift (up g)) := by
  intro D _ _ Γ x hx
  let s : ι → Plane := fun _ => up g
  let f := fun i => Body.tap (C.lab i) (up g) (x i)
  let Δ := Γ.more f
  have ha : Δ.Assigns A x := hx.ext (Γ.more_ext f)
  have hb : (Δ.shift (-s)).Assigns A x := by
    refine ⟨hx.1, ?_⟩
    rw [at_shift, zero_sub, neg_neg]
    exact at_body (.of_forall fun i => by simp [Δ,f,s,add_assoc])
  have E : Δ.charge (R.rep.shift s) x = (Δ.shift (-s)).eval R x := by
    have e := (Δ.shift (-s)).inc_shift R.rep.P (fun i z => R.rep.f i (x i z)) s
    rw [shift_shift, neg_add_cancel, shift_zero] at e
    exact e
  have H := congrArg₂ (· - ·)
    (price_shift ((Δ.shift (-s)).more (fun i => (b i).comap (x i))) s)
    (price_shift (Δ.shift (-s)) s)
  simp only [shift_more,shift_shift,neg_add_cancel,shift_zero,more_A,
    add_sub_add_right_eq_sub] at H
  rw [ProbeCalculus.Internal.Read.raise, (ProbeCalculus.Internal.Read.realizes_tap ..).eval_sup hx,
      ProbeCalculus.Internal.Read.realizes_tap _ _ hx]
  simp only [Body.comap_tap, Function.id_comp]
  rw [eval_mk ha, E, hr hb, ← H]
  simp only [Δ, f, s, Body.add_shift, Body.shift_tap, zero_add, Body.comap_add, Body.comap_tap,
    Body.comap_shift, Function.id_comp, more_more]
  abel

theorem raised1011 {R : Read C A} {b : ∀ j, Body (C.lab j) (X j)}
    (hr : R.Realizes b) (g : ℝ) :
    (R.raise g).Realizes (fun j => (Body.tap (C.lab j) 0 id + b j).shift (up g)) :=
  context1011 (R:=R) hr g

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.context1011
#print axioms Erdos366.Skeleton.Neutral.raised1011
