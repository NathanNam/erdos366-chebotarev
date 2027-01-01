import AS76CutTaps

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

open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X} {d : α → ℝ}

def canonical (Γ : Ctx T P) : World T := Internal.World.ofCtx Γ
def sample (Γ : Ctx T P) (j : ∀ i, P i → X) :
    (canonical Γ).Val (fun _ => X) := fun i ω => j i (Internal.World.generic Γ i ω)

omit [Fintype X] [Nonempty X] in
theorem assigns (h : Γ.Local (fun _ => A) f) (a : AtZero Γ f) :
    (canonical Γ).Assigns (fun _ => A) (sample Γ f) :=
  Internal.World.generic_assigns (Γ := Γ) (A := fun _ => A) (x := f) ⟨h,a⟩

theorem sees_single {M : Type} {g : X → M} {a : Plane}
    (h : (canonical Γ).Assigns (fun _ => A) (sample Γ f))
    (e : Γ.At (X := fun _ => M) (fun _ => a) (fun i => g ∘ f i)) :
    (canonical Γ).Sees (Read.tap a (Y := fun _ => M) (fun _ => g) :
      Read T (fun _ => A)) (sample Γ f) :=
  World.sees_tap.mpr ⟨h,Internal.World.generic_at
    (Γ := Γ) (x := fun i => g ∘ f i) (X := fun _ => M) e⟩

/-- Extract the old summand from the end, then supply the path in the
generic world using the zero tap of the projected old assignment. -/
def Visible (p : Path A B) :=
  ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] (Γ : Ctx T P) (j : ∀ i, P i → Y)
    (s : ℝ) (b : ∀ i, Body (T.lab i) X), Γ.Local (fun _ => B) j →
      HasBody Γ j (fun i => p.body (b i) s) →
      HasBody Γ (fun i => p.back ∘ j i) b ∧
      (AtZero Γ (fun i => p.back ∘ j i) →
        AtZero Γ j ∧ (canonical Γ).Sees (p.read T s) (sample Γ j))

theorem visible_stay (A : Env X) : Visible (stay A) := by
  intro α u T P _ _ Γ j s b hj h
  exact ⟨h,fun z => ⟨z,World.sees_bot.mpr (assigns hj z)⟩⟩

omit [Fintype X] [Nonempty X] in
theorem visible_follow (hp : Visible p) (hq : Visible q) : Visible (follow p q) := by
  intro α u T P _ _ Γ j s b hj h
  have hl : Γ.Local (fun _ => B) (fun i => q.back ∘ j i) :=
    hj.mono fun _ e => q.local_map.comp e
  obtain ⟨e,k⟩ := hq Γ j s (fun i => p.body (b i) s) hj h
  obtain ⟨m,n⟩ := hp Γ _ s b hl e
  refine ⟨m,fun z => ?_⟩
  obtain ⟨a,g⟩ := n z
  obtain ⟨u',w⟩ := k a
  refine ⟨u',World.sees_sup.mpr ⟨?_,w⟩⟩
  exact (World.sees_comap (.of_forall fun _ => q.local_map)).mpr ⟨w.assigns,g⟩

end
end Erdos366.BaseChange
