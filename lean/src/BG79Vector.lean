import BG79Step

namespace Erdos366.ReplaceGate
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
open Erdos366.TapPrice Erdos366.GateExpansion
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.GateHeat
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q R : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T R}
    {X Y G : α → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : ∀ i, P i → X i} {y : ∀ i, Q i → Y i} {w : ∀ i, R i → Y i}
    {I B J C : Sector} {a h : ℝ}
variable {F : Type} [Field F] [Finite F] {n : ℕ} {g : Angle} {d : ℝ}

abbrev Vec (n : ℕ) (F : Type) := Fin n → F

def pack (n : ℕ) (F : Type) : (Vec n F × Vec n F) ≃ (Bool × Fin n → F) where
  toFun z i := if i.1 then z.2 i.2 else z.1 i.2
  invFun x := (fun j => x (false,j), fun j => x (true,j))
  left_inv _ := rfl
  right_inv x := by funext ⟨b,i⟩; cases b <;> rfl

def convolution (n : ℕ) (F : Type) [Field F] : Vec n F →+ Vec n F →+ Vec (2*n) F where
  toFun x := {
    toFun := fun y => padded (pack n F (x,y))
    map_zero' := by funext i; simp [padded,Segre.coeff,pack]
    map_add' := by
      intro y z
      funext i
      simp [padded,Segre.coeff,pack,mul_add,Finset.sum_add_distrib,ite_add_zero] }
  map_zero' := by ext y i; simp [padded,Segre.coeff,pack]
  map_add' := by
    intro x y
    ext z i
    simp [padded,Segre.coeff,pack,add_mul,Finset.sum_add_distrib,ite_add_zero]

abbrev factor (T : Series u) (B : Sector) (n : ℕ) (F : Type) [Field F] [Finite F] :=
  Ctx.base T (fun _ => Env.atom B (Vec n F))

theorem factor_floor (T : Series u) (B : Sector) (n : ℕ) (F : Type) [Field F] [Finite F] :
    Floor (factor T B n F) B (fun _ => id) :=
  base_floor T _ (.of_forall fun _ => Env.typed_atom)

theorem split_entry (T : Series u) (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F] :
    (entry T g n F).Iso ((factor T g.left n F).prod (factor T g.right n F)) (fun _ => pack n F) where
  env := .of_forall fun _ I x y => by
    change ((g.left ≤ I → x.1 = y.1) ∧ (g.right ≤ I → x.2 = y.2)) ↔
      ∀ i, g.side i.1 ≤ I → pack n F x i = pack n F y i
    constructor
    · rintro ⟨l,r⟩ ⟨b,i⟩ e
      cases b
      · exact congrFun (l e) i
      · exact congrFun (r e) i
    · intro e
      exact ⟨fun h => funext fun i => e (false,i) h, fun h => funext fun i => e (true,i) h⟩
  body := .of_forall fun i => by
    unfold factor entry
    rw [← Ctx.base_prod,Ctx.base_b,Ctx.base_b,Body.comap_tap]
    exact le_antisymm (Body.tap_mono _ _ fun _ _ h => (pack n F).injective h)
      (Body.tap_mono _ _ fun _ _ h => congrArg (pack n F) h)

end
end Erdos366.ReplaceGate
