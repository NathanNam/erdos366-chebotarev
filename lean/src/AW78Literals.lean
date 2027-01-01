import AW78Table


namespace Erdos366.RawPacket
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

variable {β ι δ α : Type} {A : β → Type} {t : Tree β δ}

def labels (tag : β → Sector) (t : Tree β δ) := Leaves (fun J n => J = tag n) t

/-- Finite input tables have a coordinate bound even in rank zero. -/
theorem finite_bounds [Fintype ι] [∀ i, Fintype (A i)] (g : ∀ i, A i → Vec ι) :
    ∃ y : β → ℝ, ∀ i, 0 ≤ y i ∧ ∀ v, Bound (y i) (g i v) := by
  let f := fun i (p : A i × ι) => (g i p.1 p.2).natAbs
  let z := fun i => Finset.univ.sup (f i) + 1
  refine ⟨fun i => Real.log (z i),fun i => ?_⟩
  have hz : (1 : ℝ) ≤ z i := by exact_mod_cast Nat.le_add_left 1 _
  refine ⟨Real.log_nonneg hz,fun v j => ?_⟩
  rw [Real.exp_log (by linarith : (0:ℝ)<z i)]
  exact_mod_cast (le_trans (Finset.le_sup (f := f i)
    (Finset.mem_univ (v,j))) (Nat.le_succ _))

theorem tagged_inputs [Finite β] {tag : β → Sector} (ht : labels tag t)
    (g : ∀ i, A i → Vec ι) {y : β → ℝ} (hy : ∀ i, 0 ≤ y i ∧ ∀ v, Bound (y i) (g i v)) :
    Inputs (background A tag) (ports g) y t := by
  induction t with
  | leaf J n =>
    obtain rfl := (show J = tag n from ht)
    exact ⟨port_typed tag g n,(hy n).1, fun x => (hy n).2 (x n)⟩
  | node _ _ _ _ l r => exact ⟨l ht.1, r ht.2⟩

variable {u : Ultrafilter α} {T : Series u} {P : α → Type}
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    {f : ∀ i, P i → (∀ n, A n)}

theorem supplied_from_zero (hz : AtZero Γ f) (g : ∀ i, A i → Vec ι) (t : Tree β δ) :
    Supplied Γ f (ports g) t := by
  unfold AtZero at hz
  induction t with
  | leaf _ n =>
    apply hz.of_factors
    exact .of_forall fun _ _ _ eq => congrArg (ports g n) eq
  | node _ _ _ _ l r => exact ⟨l,r⟩

theorem raw_floor [Fintype β] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (T : Series u) (tag : β → Sector) (g : ∀ i, A i → Vec ι) (t : Tree β δ) :
    let Γ := Ctx.base T (X := fun _ => ∀ n, A n) (fun _ => background A tag)
    Γ.price = 0 ∧ Γ.Local (fun _ => background A tag) (fun _ => id) ∧
      AtZero Γ (X := ∀ n, A n) (fun _ => id) ∧
      Supplied Γ (fun _ => id) (ports g) t := by
  have h := Ctx.assigns_base T (X := fun _ => ∀ n, A n) (fun _ => background A tag)
  exact ⟨Ctx.price_base .., h.1, h.2, supplied_from_zero h.2 g t⟩

end
end Erdos366.RawPacket
