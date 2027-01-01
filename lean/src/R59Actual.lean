import R59Data

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane} {k : ℕ} {h : D → Fin (k+1)}
variable {X Y : Type}

abbrev Ambient (D X : Type) (Z : I → Type) (B : I → Finset Plane) :=
  (D × X) × (∀ i, ↥(B i) → Z i)

def arrange (a : Plane) (L : Layout Plane X) (D : Type) (Z : I → Type)
    (B : I → Finset Plane) : Layout Plane (Ambient D X Z B) :=
  ((Layout.atom a D).prod L).prod (Layout.pi fun i => Tap.sites (B i) (Z i))

def read (x : Ambient D X Z B) : D := x.1.1

def attach {A : Type} [Zero A] (g : D → ∀ i, Z i) (B : I → Finset Plane)
    (S : D → X → A) (x : Ambient D X Z B) : A :=
  if ∀ i, ∀ j, x.2 i j = g x.1.1 i then S x.1.1 x.1.2 else 0

def unitBody (D K : Type) [Field K] (d x : D) : K := if d = x then 1 else 0

def separated {A : Type} [Zero A] (S : D → X → A) : Prop :=
  (∀ d, S d ≠ 0) ∧ ∀ d e x, S d x ≠ 0 → S e x ≠ 0 → d = e

theorem attach_unit (g : D → ∀ i, Z i) (B : I → Finset Plane) (K : Type) [Field K]
    [Fintype I] : attach g B (unitBody D K) = standard g B K Finset.univ := by
  funext x
  simp [attach,unitBody,standard,wire]

theorem unit_separated (D K : Type) [Field K] : separated (unitBody D K) := by
  constructor
  · intro d
    exact Function.ne_iff.mpr ⟨d,by simp [unitBody]⟩
  intro d e x hx hy
  by_cases hd : d = x
  · by_cases he : e = x
    · exact hd.trans he.symm
    simp [unitBody,he] at hy
  simp [unitBody,hd] at hx

end
end Erdos366.Rear
