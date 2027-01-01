import AZ78Rise


namespace Erdos366.GuardShift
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
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {β δ : Type} {I : Sector} {r : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i}
variable {x y : ∀ i, P i → G i} {J : Sector} {z : β → ∀ i, P i → G i}
    {j : ∀ i, Q i → P i}

/-- The same output realizes the tree after any nonnegative vertical shift,
including in every extension of the shifted context. -/
def Heated (Γ : Ctx T P) (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i)
    (z : β → ∀ i, P i → G i) (r : Tree β δ) (x : ∀ i, P i → G i) :=
  ∀ s : ℝ, 0 ≤ s → Stable (Γ.shift (rise s)) I m z r x

theorem Heated.start (a : Heated Γ I m z r x) : Stable Γ I m z r x := by
  have h : (rise 0 : α → Plane) = 0 := by funext i; simp [rise]
  have v := a 0 le_rfl
  rw [h,Ctx.shift_zero] at v
  exact v

theorem Heated.pullback (a : Heated Γ I m z r x) (e : Γ.Ext Λ j) :
    Heated Λ I m (pull z j) r (fun i => x i ∘ j i) :=
  fun s hs => stable_pull (a s hs) (e.shift _)

theorem hot_node {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    {l : Tree β δ} {k : δ} (ht : Ordered I (.node J k r l))
    (a : Heated Γ I m z r x) (b : Heated Γ I m z l y) :
    let w := fun i p => m k i (x i p) (y i p)
    Γ.Supplies (chip T G I J d) w ∧
    Heated (Γ.att (chip T G I J d) w) I m (pull z (fun _ => Prod.fst)) (.node J k r l)
      (get P T G I J d) := by
  intro w
  have f := product_floor (inside ht.2.2.1) (inside ht.2.2.2) a.start.1 b.start.1 (m k)
  let R := chip T G I J d
  let E := Γ.att R w
  let aux := get P T G I J d
  have e := Γ.att_ext R w
  obtain ⟨g,h⟩ := node_floor (d := d) Γ w I J
  have diff : E.Typed I ((fun i v => w i v.1) - aux) := by
    filter_upwards [f.1.ext e,g.1] with i hf hg
    intro p q eq
    exact congrArg₂ (· - ·) (hf eq) (hg.mono ht.1 eq)
  refine ⟨chip_free ht.1 f,?_⟩
  intro s hs
  have hv := probe_up (R := high T G I J d) diff h hs
  have hy := floor_up g hs
  refine ⟨hy,?_⟩
  intro Q _ _ Δ j u
  have path := (e.shift (rise s)).trans u
  refine ⟨_,_,(a s hs).2 path,(b s hs).2 path,?_⟩
  exact fragment_port (x := fun i q => w i (j i q).1) (y := fun i => aux i ∘ j i)
    hd ht.1 (floor_pull hy u) ((floor_up f hs).1.ext path) (hv.ext u)

end
end Erdos366.GuardShift
