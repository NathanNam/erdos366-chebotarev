import CT11Replay
namespace Erdos366.PacketFamily
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

variable {E : Type} [Field E] [NumberField E] {R : Type} [Ring R]
    {K X Y ι β : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y}
    {I : Sector} {H S : ℝ} {x : K → β → X → Vec ι}
    {t : Tree β Unit} {a₀ : K → β → ℝ} {f : Vec ι ≃+ R}

/-- A finite partial family. Its spaces, maps and body are fixed
outside all models. Keep the list of installed labels as an index. -/
def BuiltOn (E : Type) [Field E] [NumberField E] (A : Env X)
    (f : Vec ι ≃+ R) (I : Sector) (S H : ℝ) (t : Tree β Unit)
    (x : K → β → X → Vec ι) (a₀ : K → β → ℝ) (s : Finset K)
    (B : Env Y) (j : Y → X) (b : Family Y) (z : K → Y → Vec ι) : Prop :=
  B.Local A j ∧ HasFloor b ∧
  Account B b (∑ _a ∈ s, expense ι t H S) ∧
  (∀ a ∈ s, B.Typed (rootSector t) (z a) ∧
    ∀ y, Bound (sizeCost S (fun _ => coordinates f) (a₀ a) t) (z a y)) ∧
  ∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ),
    Replay (Ctx.base L.series (fun _ => A)) (actual L B b) (fun _ => j)
      (∑ _a ∈ s, Erdos366.BaseChange.error L.U ι t (fun _ => 1) H S) ∧
    ∀ a ∈ s, ∀ h : ℝ, h * 3^depth t ≤ 3*H →
      Shadow (actual L B b) I (fun n _ => f ∘ x a n ∘ j) t h (fun _ => f ∘ z a)

theorem start (E : Type) [Field E] [NumberField E]
    (A : Env X) (f : Vec ι ≃+ R) (I : Sector) (S H : ℝ) (t : Tree β Unit)
    (x : K → β → X → Vec ι) (a₀ : K → β → ℝ) :
    BuiltOn E A f I S H t x a₀ ∅ A id (fun P => tap P 0 id) (fun _ _ => 0) := by
  refine ⟨fun _ _ _ h => h, fun _ => holds_tap, ?_, by simp, ?_⟩
  · rw [Finset.sum_empty]
    exact start_floor A
  intro v κ L
  rw [actual_id, Finset.sum_empty]
  exact ⟨replay_empty _,by simp⟩

variable {s : Finset K} {b : Family Y} {j : Y → X} {z : K → Y → Vec ι}

/-- Install one additional tree over the actual old assignment.
The earlier maps are projected, not recomputed. -/
theorem add_packet (old : BuiltOn E A f I S H t x a₀ s B j b z)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t)
    {a : K} (ha : a ∉ s) (hx : Inputs A (x a) (a₀ a) t) :
    ∃ (Z : Type) (_ : Fintype Z) (_ : Nonempty Z) (C : Env Z)
      (p : Path B C) (w : Z → Vec ι) (r : Design),
      Layout I S H (fun _ => coordinates f) r (replace j (x a)) t p w ∧
      BuiltOn E A f I S H t x a₀ (insert a s) C (j ∘ p.back)
        (fun P => p.body (b P) 1) (Function.update (fun k => z k ∘ p.back) a w) := by
  obtain ⟨loc,hb,ac,ty,q⟩ := old
  have input := replace_inputs loc hx
  obtain ⟨Z,fz,nz,C,p,w,form,_,size,_,_⟩ :=
    Erdos366.QuotientTerm.construct (fun _ => coordinates f) hS hH ht input
  obtain ⟨r,d⟩ := Erdos366.BaseChange.mark form
  obtain ⟨tw,run⟩ := tree_account d ht input
  obtain ⟨ac',hb'⟩ := run ac hb
  refine ⟨Z,fz,nz,C,p,w,r,d,loc.comp p.local_map,hb',?_,?_,?_⟩
  · rw [Finset.sum_insert ha,add_comm]
    exact ac'
  · intro k hk
    rcases Finset.mem_insert.mp hk with eq|mem
    · subst k
      rw [Function.update_self]
      exact ⟨tw,size⟩
    · have ne : k ≠ a := fun e => ha (e ▸ mem)
      rw [Function.update_of_ne ne]
      exact ⟨(ty k mem).1.comp p.local_map,fun y => (ty k mem).2 (p.back y)⟩
  intro v κ L
  obtain ⟨previous,prior⟩ := q L
  have step := next_replay L f d hS hH ht input hb
  refine ⟨?_,?_⟩
  · rw [Finset.sum_insert ha,add_comm]
    exact replay_more previous step
  intro k hk h lim
  rcases Finset.mem_insert.mp hk with eq|mem
  · subst k
    rw [Function.update_self]
    exact next_shadow L f d hS hH ht input hb lim
  · have ne : k ≠ a := fun e => ha (e ▸ mem)
    rw [Function.update_of_ne ne]
    exact keep_shadow (prior k mem h lim) step.1

end
end Erdos366.PacketFamily
