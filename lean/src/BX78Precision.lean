import BW78Finish
import RootBill
namespace Erdos366.AlignGate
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

open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate

section
variable {X Y ι β α : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {U : Env X} {V : Env Y} {p : Path U V}
    {I : Sector} {s : ℝ} {t : Tree β Unit} {x : β → X → Vec ι}
    {v : Y → Vec ι} {r : Design} {a₀ : β → ℝ}
    {u : Ultrafilter α} {T : Series u} {P : α → Type} [∀ i, Fintype (P i)]
    [∀ i, Nonempty (P i)] {Γ : Ctx T P} {f : ∀ i, P i → X}
    {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}
    {R : Type} [Ring R] {D e G : ℕ}

/-- Use a sequence tending to infinity directly. No restriction on the
cardinality of the precision index is necessary in this argument. -/
theorem precision_rates {d : α → ℝ} (hlim : Tendsto d (u : Filter α) atTop) (basis : Vec ι ≃+ R)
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
  constructor
  · intro n fits h ha hh q
    obtain ⟨w,hw,bd⟩ := term_price a b c.1 hS hH ht hx lc g z hs ha (Erdos366.BillGate.height t hs hh) fits hlim q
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
      (shadow_price a b c.1 hS hH ht hx g z hs ha (Erdos366.BillGate.height t hs hh) (ring_rule basis φ) hw)
  · intro q
    obtain ⟨w,hw,uniq⟩ := projection_price hlim ht hz m q
    refine ⟨w,fun w' => ⟨uniq w',?_⟩,?_⟩
    · rintro rfl; exact hw
    exact tally he hb hd hj hk hs
      (projected_shadow a b c.1 hS hH ht hx g z hs ha (Erdos366.BillGate.height t hs hh) (ring_rule basis φ) hw)

end
section
variable {β : Type}
open Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {Z : Type} [Fintype Z]
  {G D : ℕ} {α : Type} {u : Ultrafilter α} {T : Series u}
  {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
  {Y : Type} [Fintype Y] [Nonempty Y] {V : Env Y} {I : Sector}

variable {L : β → Set (Fin (batch G) → 𝓞 E)}
  {U : Env (Code L)} {r : Design}
  {p : Path U V} {v : Y → Vec (Fin (batch G) × Index E)}
  {t : Tree β Unit} {Γ : Ctx T P} {f : ∀ i, P i → Code L}


omit [Fintype Z] in
/-- Extract the price on the actual matrix readings, before applying any
lower estimate. The output and extension are those of UniformOver. -/
theorem single_install [Fintype β] [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    {d : α → ℝ} (hlim : Tendsto d (u : Filter α) atTop)
    (A : Sites (𝓞 E) Z (batch G))
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (hg : 4 ≤ log G) (hd : depth t ≤ D) (hj : Centered (radius G) (rootSector t))
    (ht : Ordered I t) {a₀ : β → ℝ}
    (hx : Inputs U (Erdos366.ImageGate.inputs M L) a₀ t)
    (la : Layout I (slack G) (cap t G) (fun _ => coordinates (table A.pos A.delta (frame E)))
      r (Erdos366.ImageGate.inputs M L) t p v)
    (lc : Γ.Local (fun _ => U) f) (sup : Supplied Γ f (Erdos366.ImageGate.inputs M L) t)
    (z : AtZero Γ f ∨ Determines (Erdos366.ImageGate.inputs M L) t)
    (run : UniformOver p I (fun _ => coordinates (table A.pos A.delta (frame E))) r
      (Erdos366.ImageGate.inputs M L) t v Γ f D (finrank ℚ E) G) :
    ∃ (k : ∀ i, Copy (Γ.A i) Y),
      Same p f Γ k I (slack G) (cap t G) (fun _ => coordinates (table A.pos A.delta (frame E)))
        r (Erdos366.ImageGate.inputs M L) t v ∧
      ∃ Δ : Ctx T (fun i => (k i).V),
        Estimate p Γ k (Erdos366.ImageGate.inputs M L) t v (fun _ => 1) (cap t G) (slack G) f Δ ∧
        (∀ C : ℝ, Ready D (finrank ℚ E) G C → Within p Γ k Δ (fun _ => 1) t G C) ∧
        LiteralRates D (finrank ℚ E) G 1 p I (fun _ => coordinates (table A.pos A.delta (frame E)))
          (Erdos366.ImageGate.inputs M L) t v Γ f k Δ ∧
        ImageRates A D M I t v Γ f k Δ 1 := by
  have hk : Fintype.card (Fin (batch G) × Index E) = batch G * finrank ℚ E := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact congrArg (batch G * ·)
      ((finrank_eq_card_chooseBasisIndex ℤ (𝓞 E)).symm.trans (RingOfIntegers.rank E))
  obtain ⟨k,b,go⟩ := run
  obtain ⟨Δ,c,w⟩ := go (fun _ => 1) (.of_forall fun _ => zero_le_one)
  let B := table A.pos A.delta (frame E)
  obtain ⟨lit,priced⟩ := precision_rates hlim B finrank_pos A.pos hg hd hj hk ht hx la b lc sup z zero_le_one c
  have rφ : ImageRates A D M I t v Γ f k Δ 1 := by
    intro R _ _ φ
    have fe : Erdos366.TapPrice.inputs (reduced B φ) (Erdos366.ImageGate.inputs M L) f =
        (fun n i w => φ i (transformed A M L n (f i w n))) := by
      funext n i w
      exact congrArg (φ i) (matrix_read (δ := A.delta) (M := M) A.pos (f i w) n)
    have rate := priced φ
    rw [fe] at rate
    exact rate
  exact ⟨k,b,Δ,c,fun C h => (w C h).1,lit,rφ⟩

end
end
end Erdos366.AlignGate
