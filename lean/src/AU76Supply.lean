import AU76Jet
import AU76Ring

namespace Erdos366.Projection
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
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

section
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

variable {β δ : Type} {t : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i} {z : β → ∀ i, P i → G i}
    {b : Asymptotic u} {k : ∀ i, D i → P i}

/-- Repeat only the free path. There is no comparison of the costs
of the two vertical extensions, which can be arbitrary. -/
theorem common (p : FreePath Γ Δ j b) (e : Γ.Ext Ξ k) :
    ∃ (U : α → Type) (_ : ∀ i, Finite (U i)) (_ : ∀ i, Nonempty (U i))
      (Λ : Ctx T U) (a : ∀ i, U i → D i) (c : ∀ i, U i → Q i),
      FreePath Ξ Λ a b ∧ Δ.Ext Λ c ∧ (∀ i, j i ∘ c i = k i ∘ a i) := by
  induction p with
  | start => exact ⟨_,_,_,Ξ,fun _ => id,k,.start,e,fun _ => rfl⟩
  | @push Q G _ _ _ _ Δ j b R x _ h ih =>
    obtain ⟨U,_,_,Λ,a,c,q,g,comm⟩ := ih
    refine ⟨_,_,_,_,_,_,.push q (h.ext g),g.att R x,?_⟩
    intro i
    funext z
    exact congrFun (comm i) z.1

/-- If one free evaluation supplies the reading, so does a matching
typed output in any extension. Test in each further extension by
bringing over the chosen evaluation there, then remove the free steps. -/
theorem transfer {v : ∀ i, Q i → G i} {w : ∀ i, D i → G i}
    (a : Test T G (rootSector t) h) (p : FreePath Γ Δ j b)
    (y : Stable Δ I m (pull z j) t v)
    (s : Δ.Supplies a.probe (fun i => a.ψ i ∘ v i))
    (e : Γ.Ext Ξ k) (ty : Ξ.Typed (rootSector t) w)
    (hw : Matches Ξ I m (pull z k) t h w) :
    Ξ.Supplies a.probe (fun i => a.ψ i ∘ w i) := by
  intro E _ _ Ω l r
  obtain ⟨U,_,_,Λ,f,g,d,u,c⟩ := common p (e.trans r)
  have y' := stable_pull y u
  have eq : pull (pull z j) g = pull (pull z k) (fun i => l i ∘ f i) :=
    congrArg (pull z) (funext c)
  rw [eq] at y'
  have r' := r.trans (extends_free d)
  have hx := hw r' _ y'
  have o := project_price a (ty.ext r') y'.1.1 hx Λ.ext_refl
  exact (preserved d (point a (fun i => w i ∘ l i))).symm.trans (o.trans (s u))

end

variable {X Y ι β δ α : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y} {p : Path A B}
    {I : Sector} {H S s h : ℝ} {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι}
    {v : Y → Vec ι} {r : Design} {a₀ : β → ℝ}
    {u : Ultrafilter α} {T : Series u} {P : α → Type} [∀ i, Fintype (P i)]
    [∀ i, Nonempty (P i)] {Γ : Ctx T P} {f : ∀ i, P i → X}
    {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {m : δ → ∀ i, G i →+ G i →+ G i} {φ : ∀ i, Vec ι →+ G i}

variable {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] {Ξ : Ctx T D}
    {j : ∀ i, D i → P i} {c₀ : Asymptotic u} {w : ∀ i, D i → G i}

theorem shadow_supply (a : Layout I S H F r x t p v)
    (b : Same p f Γ k I S H F r x t v) (c : Launched Γ k (fun _ => s) f x t Δ)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t)
    (g : Supplied Γ f x t) (z : AtZero Γ f ∨ Determines x t)
    (hs : 0 ≤ s) (ha : 0 ≤ h) (hh : h * 3^depth t ≤ 3*(s*H))
    (hf : Compatible F φ m)
    (req : Test T G (rootSector t) h)
    (chain : FreePath Γ Ξ j c₀) (stable : Stable Ξ I m (pull (inputs φ x f) j) t w)
    (given : Ξ.Supplies req.probe (fun i => req.ψ i ∘ w i)) :
    Δ.Supplies req.probe (fun i => req.ψ i ∘ output φ v k i) :=
  transfer req chain stable given (extends_ctx b c)
    ((installed b ht hx hS hH (.of_forall fun _ => hs) c).1.mono
      fun i hi _ _ e => congrArg (φ i) (hi e))
    (match_shadow a b c hS hH ht hx (z.elim id (recover g)) hs ha hh hf)

open OAI.NumberTheory.Beal.Jets
theorem shadow_jet (a : Layout I S H F r x t p v)
    (b : Same p f Γ k I S H F r x t v) (c : Launched Γ k (fun _ => s) f x t Δ)
    (hS : 1 ≤ S) (hH : 0 ≤ H) (ht : Ordered I t) (hx : Inputs A x a₀ t)
    (g : Supplied Γ f x t) (z : AtZero Γ f ∨ Determines x t)
    (hs : 0 ≤ s) (ha : 0 ≤ h) (hh : h * 3^depth t ≤ 3*(s*H))
    (hf : Compatible F φ m)
    {p₀ : Nat.Primes} {K : Type} [Field K] [NumberField K] {b₀ : Budget p₀}
    {C : Prism p₀ K} (L : Frame T C b₀) (slot : Slot p₀ K) (n : ℕ)
    {strip : Strip b₀} (ceiling : strip.Ceil h) (ψ : ∀ i, G i →+ L.X i)
    (chain : FreePath Γ Ξ j c₀) (stable : Stable Ξ I m (pull (inputs φ x f) j) t w)
    (given : Ξ.Supplies (Internal.Probe.rep (L.jet (rootSector t) slot n strip).raw)
      (fun i => ψ i ∘ w i)) :
    Δ.Supplies (Internal.Probe.rep (L.jet (rootSector t) slot n strip).raw)
      (fun i => ψ i ∘ output φ v k i) :=
  shadow_supply a b c hS hH ht hx g z hs ha hh hf
    (frameRead L (rootSector t) slot n ceiling ψ) chain stable given

end
end Erdos366.Projection
