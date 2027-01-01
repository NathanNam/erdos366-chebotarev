import AT76Stable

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
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

variable {β δ : Type} {t : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i} {z : β → ∀ i, P i → G i}


variable {W : World T} {p q : β → W.Val G} {y : W.Val G}

theorem change_leaves (e : ∀ n, ∀ᶠ i in u, p n i = q n i)
    (hy : Realizes W I m p t y) :
    ∃ y', Realizes W I m q t y' ∧ ∀ᶠ i in u, y i = y' i := by
  induction t generalizing y with
  | leaf J n =>
    change y = p n at hy
    subst y
    exact ⟨_,rfl,e n⟩
  | node J k l r il ir =>
    obtain ⟨a,b,ha,hb,hf⟩ := hy
    obtain ⟨a',da,ea⟩ := il ha
    obtain ⟨b',db,eb⟩ := ir hb
    refine ⟨y,⟨a',b',da,db,hf.1,?_⟩,.of_forall fun _ => rfl⟩
    intro h
    obtain ⟨c,hc⟩ := hf.2 h
    refine ⟨c,hc.congr ?_⟩
    filter_upwards [ea,eb] with i f g
    funext w
    change m k i (a i w) (b i w) - y i w = m k i (a' i w) (b' i w) - y i w
    rw [f,g]

theorem apply_cover {v : W.Val G} {H : ℝ} (c : Covers W I m q H t v)
    (e : ∀ n, ∀ᶠ i in u, p n i = q n i)
    (hy : Realizes W I m p t y) (ha : 0 ≤ h) (hh : h*3^depth t ≤ 3*H) :
    W.At (up h) (v-y) := by
  obtain ⟨y',f,k⟩ := change_leaves e hy
  apply (c.1 y' f h ha hh).congr
  filter_upwards [k] with i hi
  exact congrArg (v i - ·) hi.symm

end
end Erdos366.TapPrice
