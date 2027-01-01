import AT76Fragment

namespace Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

theorem node_floor {d : α → ℝ} (Γ : Ctx T P) (x : ∀ i, P i → G i) (I J : Sector) :
    let E := Γ.att (chip T G I J d) x
    let y := get P T G I J d
    Floor E J y ∧ E.Supplies (high T G I J d).rep ((fun i z => x i z.1)-y) := by
  intro E y
  obtain ⟨ty,h,k⟩ := unpack Γ x J (Raw.tap 0) (high T G I J d).rep
  refine ⟨⟨?_,Ctx.supplies_tap.mp h.neg⟩,?_⟩
  · exact ty.mono fun i hi _ _ eq => congrArg Neg.neg (hi eq)
  · apply k.congr
    filter_upwards with i
    funext z
    exact (sub_neg_eq_add _ _).symm

omit [∀ i, Finite (G i)] in
theorem product_floor {B C : Sector} (l : B ≤ I) (r : C ≤ I)
    (hx : Floor Γ B x) (hy : Floor Γ C y) (m : ∀ i, G i →+ G i →+ G i) :
    Floor Γ I (fun i z => m i (x i z) (y i z)) := by
  constructor
  · filter_upwards [hx.1,hy.1] with i ax ay
    intro v w e
    dsimp only
    rw [ax.mono l e,ay.mono r e]
  · exact (hx.2.pair hy.2).map (fun i z => m i z.1 z.2)

theorem chip_free {d : α → ℝ} (hJ : J ≤ I) (hx : Floor Γ I x) :
    Γ.Supplies (chip T G I J d) x := patch_free hJ (floor_has hx)

end
end Erdos366.TapPrice
