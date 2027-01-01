import BY78Tap
namespace Erdos366.LiteralGate
open Erdos366.BillGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {β ι X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {U : Env X} {V : Env Y} {p : Path U V}
    {t : Tree β Unit} {x : β → X → Vec ι} {v : Y → Vec ι}
    {α : Type} {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {f : ∀ i, P i → X} {k : ∀ i, Copy (Γ.A i) Y}
    {Δ : Ctx T (fun i => (k i).V)} {d : α → ℝ} {H S : ℝ}
    {I : Sector} {F : Unit → Law ι} {r : Design} {D e G : ℕ}

/-- A typed literal output, free at zero and still free in every extension.
The price clause concerns the literal tap itself, without a seed subtraction. -/
def ZeroTap (J : Sector) (Ξ : Ctx T P) (y : ∀ i, P i → Vec ι) :=
  Ξ.Typed (X := fun _ => Vec ι) J y ∧ Ξ.At (X := fun _ => Vec ι) 0 y ∧
  toll Ξ y 0 = 0 ∧
  ∀ {Q : α → Type} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    {Ω : Ctx T Q} {j : ∀ i, Q i → P i}, Ξ.Ext Ω j →
    Ω.Typed (X := fun _ => Vec ι) J (fun i => y i ∘ j i) ∧
    Ω.At (X := fun _ => Vec ι) 0 (fun i => y i ∘ j i) ∧
    toll Ω (fun i => y i ∘ j i) 0 = 0

omit [Fintype ι] [DecidableEq ι] in
theorem free_zero {y : ∀ i, P i → Vec ι} (h : Γ.At (X := fun _ => Vec ι) 0 y) :
    toll Γ y 0 = 0 := by
  unfold toll Erdos366.Literal.raise
  rw [up_zero]
  exact sub_eq_zero.mpr (Ctx.Free.price h)

omit [Fintype X] [Nonempty X] [DecidableEq ι] in
theorem zero_of_estimate (a : Estimate p Γ k x t v d H S f Δ) :
    ZeroTap (rootSector t) Δ (fun i => v ∘ (k i).top) := by
  have ty := a.2.2.1
  have hz := a.2.2.2.1
  refine ⟨ty,hz,free_zero hz,?_⟩
  intro Q q n Ω j h
  exact ⟨ty.ext h,hz.ext h,free_zero (hz.ext h)⟩

/-- One copy before every scaling, including zero. Each dilation is common
to the installed sites, but may vary with the precision index. -/
def Scales (p : Path U V) (I : Sector) (F : Unit → Law ι) (r : Design)
    (x : β → X → Vec ι) (t : Tree β Unit) (v : Y → Vec ι) (D e G : ℕ) :=
  ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] (Γ : Ctx T P) (f : ∀ i, P i → X),
    Γ.Local (fun _ => U) f → Supplied Γ f x t →
    ∃ k : ∀ i, Copy (Γ.A i) Y, Same p f Γ k I (slack G) (cap t G) F r x t v ∧
      ∀ d : α → ℝ, (∀ᶠ i in u, 0 ≤ d i) →
        ∃ Δ : Ctx T (fun i => (k i).V),
          Estimate p Γ k x t v d (cap t G) (slack G) f Δ ∧
          ZeroTap (rootSector t) Δ (fun i => v ∘ (k i).top) ∧
          ∀ a : ℝ, Ready D e G a → Within p Γ k Δ d t G a

theorem all_scales {a₀ : β → ℝ} (he : 0 < e) (hg : 4 ≤ log G)
    (hd : depth t ≤ D) (hj : Centered (radius G) (rootSector t))
    (hk : Fintype.card ι = batch G * e)
    (ht : Ordered I t) (hx : Inputs U x a₀ t)
    (la : Layout I (slack G) (cap t G) F r x t p v) :
    Scales p I F r x t v D e G := by
  intro α u T P fp np Γ f loc sup
  have hs : 1 ≤ slack G := one_le_pow₀ (show 1 ≤ log G by linarith)
  have hh : 0 ≤ cap t G := by unfold cap marker; positivity
  obtain ⟨k,b,go⟩ := upgrade he hd hj hk (in_context la ht hx hs hh loc sup)
  refine ⟨k,b,fun d nonneg => ?_⟩
  obtain ⟨Δ,s,con⟩ := go d nonneg
  exact ⟨Δ,s,zero_of_estimate s,fun a ready => (con a ready).1⟩

end
end Erdos366.LiteralGate
