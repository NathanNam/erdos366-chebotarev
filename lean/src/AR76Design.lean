import AR76Path

namespace Erdos366.QuotientTerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {X Y Z ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype ι] [DecidableEq ι]
    {A : Env X} {B : Env Y} {C : Env Z} {I J : Sector} {H S s a : ℝ}
variable {t l k : Tree β δ} {m : δ} {F : δ → Law ι}
    {x : β → X → Vec ι} {a₀ : β → ℝ} {p : Path A B} {q : Path B C}
    {v : Y → Vec ι} {w : Z → Vec ι}

def sizeCost (S : ℝ) (F : δ → Law ι) (a₀ : β → ℝ) : Tree β δ → ℝ
  | .leaf _ n => a₀ n
  | .node _ m l r => sizeCost S F a₀ l + sizeCost S F a₀ r +
      Real.log (1 + ∑ j, rowMass (F m) j) + 2*S

def nodes : Tree β δ → ℕ
  | .leaf _ _ => 0
  | .node _ _ l r => nodes l + nodes r + 1

def Inputs (A : Env X) (x : β → X → Vec ι) (a₀ : β → ℝ) (t : Tree β δ) :=
  Leaves (fun B n => A.Typed B (x n) ∧ 0 ≤ a₀ n ∧ ∀ w, Bound (a₀ n) (x n w)) t

def throughPath (p : Path A B) (x : β → X → Vec ι) := fun n => x n ∘ p.back

omit [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem inputs_pull (p : Path A B) (hx : Inputs A x a₀ t) :
    Inputs B (throughPath p x) a₀ t := by
  induction t with
  | leaf D n => exact ⟨hx.1.comp p.local_map,hx.2.1,fun y => hx.2.2 (p.back y)⟩
  | node _ _ _ _ il ir => exact ⟨il hx.1,ir hx.2⟩

omit [Fintype X] [Nonempty X] in
theorem size_nonneg (F : δ → Law ι) (hS : 1 ≤ S) (hx : Inputs A x a₀ t) :
    0 ≤ sizeCost S F a₀ t := by
  induction t with
  | leaf D n => exact hx.2.1
  | node J m l r il ir =>
    obtain ⟨c,ec,hc,_⟩ := mass_exists (F m)
    rw [sizeCost,← ec]
    linarith [il hx.1,ir hx.2]

def Compatible (F : δ → Law ι) {α : Type} {G : α → Type} [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, Vec ι →+ G i) (f : δ → ∀ i, G i →+ G i →+ G i) :=
  ∀ m i a b, f m i (φ i a) (φ i b) = φ i (F m a b)

def Observed (I : Sector) (H : ℝ) (F : δ → Law ι) (x : β → X → Vec ι)
    (t : Tree β δ) (p : Path A B) (v : Y → Vec ι) :=
  ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {s : ℝ}, 0 ≤ s → ∀ {w : W.Val (fun _ => Y)}, W.Sees (p.read T s) w →
    ∀ {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
      (φ : ∀ i, Vec ι →+ G i) (f : δ → ∀ i, G i →+ G i →+ G i),
      Compatible F φ f →
      Approx W I f (fun n => image W (backVal W p w) φ (x n)) (s*H) t (image W w φ v)

end
end Erdos366.QuotientTerm
