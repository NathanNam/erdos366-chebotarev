import AS76Fresh

namespace Erdos366.BaseChange
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm
open scoped Classical
open Filter

variable {X Y Z U V W ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]
    {A : Env X} {B : Env Y} {C : Env Z} {D : Env U} {E : Env V} {G : Env W}
    {I J : Sector} {H S s a : ℝ} {p : Path A B} {p' : Path D E} {q : Path B C} {q' : Path E G}
    {σ : U → X} {τ : V → Y} {ρ : W → Z}

variable {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι} {v : Y → Vec ι}
    {r : Design} {a₀ : β → ℝ}

/-- A projected path in the changed environment. The finite index type may
vary at every term of the sequence. -/
structure Copy (D : Env U) (Y : Type) where
  V : Type
  [fin : Fintype V]
  [ne : Nonempty V]
  E : Env V
  run : Path D E
  top : V → Y

attribute [instance] Copy.fin Copy.ne

def Fits (p : Path A B) (σ : U → X) (q : Copy D Y)
    (I : Sector) (S H : ℝ) (F : δ → Law ι) (r : Design)
    (x : β → X → Vec ι) (t : Tree β δ) (v : Y → Vec ι) :=
  Square p q.run σ q.top ∧ Layout I S H F r (replace σ x) t q.run (v ∘ q.top)

omit [Fintype X] [Nonempty X] in
theorem copied {k : Copy D Y} (h : Fits p σ k I S H F r x t v)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) (hS : 1 ≤ S) (hH : 0 ≤ H) :
    Priced S H (replace σ x) t k.run (v ∘ k.top) :=
  (valid h.2 hS hH ht (replace_inputs h.1.lower hx)).2.1

theorem copy_exists (h : Layout I S H F r x t p v) (D : Env U) (σ : U → X) :
    ∃ q : Copy D Y, D.Local A σ → Fits p σ q I S H F r x t v := by
  by_cases e : D.Local A σ
  · obtain ⟨V,i,j,E,k,τ,hk⟩ := transport h e
    exact ⟨⟨V,E,k,τ⟩,fun _ => hk⟩
  · exact ⟨⟨U,D,stay D,fun _ => Classical.arbitrary Y⟩,fun a => False.elim (e a)⟩

end
end Erdos366.BaseChange
