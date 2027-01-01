import BW78Rates
namespace Erdos366.BillGate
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

open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate

variable {X Y ι β α : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {U : Env X} {V : Env Y} {p : Path U V}
    {I : Sector} {s : ℝ} {t : Tree β Unit} {x : β → X → Vec ι}
    {v : Y → Vec ι} {r : Design} {a₀ : β → ℝ}
    {u : Ultrafilter α} {T : Series u} {P : α → Type} [∀ i, Fintype (P i)]
    [∀ i, Nonempty (P i)] {Γ : Ctx T P} {f : ∀ i, P i → X}
    {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
    {R : Type} [Ring R] {D e G : ℕ}

/-- The finite code is only used to name the term in the old context.
The actual bill on the left reads the literal integer tuple. -/
def LiteralRates (D e G : ℕ) (s : ℝ) (_p : Path U V)
    (I : Sector) (F : Unit → Law ι) (x : β → X → Vec ι) (t : Tree β Unit) (v : Y → Vec ι)
    (Γ : Ctx T P) (f : ∀ i, P i → X) (k : ∀ i, Copy (Γ.A i) Y)
    (Δ : Ctx T (fun i => (k i).V)) :=
  ∀ n : ℕ, Fits v n →
    ∀ h : ℝ, 0 ≤ h → h ≤ s * marker G → ∀ q : Menu T P h, ∃ w : Asymptotic u,
      (∀ w', Quote Γ I (rules α F n)
        (Erdos366.TapPrice.inputs (Erdos366.Literal.reduction α ι n) x f) t q w' ↔ w' = w) ∧
      Tally D e G t s (Erdos366.Literal.charge q Δ (fun i => (k i).run.back)
        (fun i => v ∘ (k i).top) - w)

/-- This comparison applies to the given layout and the very same
installation. The term may require a further extension to evaluate. -/
theorem read_prices [Countable α] (free : ∀ i, u ≠ pure i) (basis : Vec ι ≃+ R)
    (he : 0 < e) (hb : 0 < batch G) (hg : 4 ≤ log G)
    (hd : depth t ≤ D) (hj : Centered (radius G) (rootSector t))
    (hk : Fintype.card ι = batch G * e)
    (ht : Ordered I t) (hx : Inputs U x a₀ t)
    (a : Layout I (slack G) (cap t G) (fun _ => coordinates basis) r x t p v)
    (b : Same p f Γ k I (slack G) (cap t G) (fun _ => coordinates basis) r x t v)
    (lc : Γ.Local (fun _ => U) f) (g : Supplied Γ f x t) (z : AtZero Γ f ∨ Determines x t)
    (hs : 0 ≤ s) (c : Estimate p Γ k x t v (fun _ => s) (cap t G) (slack G) f Δ) :
    LiteralRates D e G s p I (fun _ => coordinates basis) x t v Γ f k Δ ∧
    ∀ {B : α → Type} [∀ i, Finite (B i)] [∀ i, Ring (B i)] (φ : ∀ i, R →+* B i),
      Rates D e G s Γ Δ (fun i => (k i).run.back) I (fun _ _ => AddMonoidHom.mul)
        (Erdos366.TapPrice.inputs (reduced basis φ) x f) t (output (reduced basis φ) v k) := by
  have hS : 1 ≤ slack G := one_le_pow₀ (show 1 ≤ log G by linarith)
  have hH : 0 ≤ cap t G := by unfold cap marker; positivity
  obtain ⟨d,hlim⟩ := Erdos366.ImageGate.precision free
  constructor
  · intro n fits h ha hh q
    obtain ⟨w,hw,bd⟩ := term_price a b c.1 hS hH ht hx lc g z hs ha (height t hs hh) fits hlim q
    exact ⟨w,hw,tally he hb hd hj hk hs bd⟩
  intro B _ _ φ h ha hh
  let m : Unit → ∀ i, B i →+ B i →+ B i := fun _ _ => AddMonoidHom.mul
  have hz := supplied_inputs hx lc g (reduced basis φ)
  constructor
  · intro q
    obtain ⟨w,hw,uniq⟩ := Erdos366.TapPrice.price hlim ht hz m q
    refine ⟨w,fun w' => ⟨uniq w',?_⟩,?_⟩
    · rintro rfl; exact hw
    exact tally he hb hd hj hk hs
      (shadow_price a b c.1 hS hH ht hx g z hs ha (height t hs hh) (ring_rule basis φ) hw)
  · intro q
    obtain ⟨w,hw,uniq⟩ := projection_price hlim ht hz m q
    refine ⟨w,fun w' => ⟨uniq w',?_⟩,?_⟩
    · rintro rfl; exact hw
    exact tally he hb hd hj hk hs
      (projected_shadow a b c.1 hS hH ht hx g z hs ha (height t hs hh) (ring_rule basis φ) hw)

end
end Erdos366.BillGate
