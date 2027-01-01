import CK11Group
namespace Erdos366.RemovalGate
noncomputable section
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 3800000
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


open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open Erdos366.MixedGate

/-- An individual arithmetic installation. The matrices, alphabets, heights
and variables can differ even within a side. -/
structure LeafData (E : Type) [Field E] [NumberField E] (G : ℕ)
    {β : Type} [Fintype β] (tag : β → Sector)
    {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] (Γ : Ctx T P) where
  M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)
  L : β → Set (Fin (batch G) → 𝓞 E)
  [fin : ∀ l, Fintype ↥(L l)]
  [ne : ∀ l, Nonempty ↥(L l)]
  a : β → ℝ
  hm : ∀ n i j (σ : E →+* ℂ), ‖σ (M n i j)‖ ≤ exp (3*(log G)^3)
  ha : ∀ n, 0 ≤ a n
  hl : ∀ n (b : ↥(L n)) j (σ : E →+* ℂ), ‖σ (b.val j)‖ ≤ exp (a n)
  f : ∀ i, P i → Code L
  loc : Γ.Local (fun _ => background (fun n => ↥(L n)) tag) f
  zero : AtZero Γ f

def signals {E : Type} [Field E] [NumberField E] {G : ℕ}
    {β : Type} [Fintype β] {tag : β → Sector}
    {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    {R : Type} [Ring R] (B : Vec (Fin (batch G) × Index E) ≃+ R)
    (d : LeafData E G tag Γ) : β → ∀ i, P i → R :=
  fun n i w => B (Erdos366.ImageGate.inputs d.M d.L n (d.f i w))

theorem packets (E : Type) [Field E] [NumberField E] (D : ℕ) (C : ℝ) :
    ∀ᶠ G : ℕ in atTop, Ready D (finrank ℚ E) G C ∧
    ∀ (S : Finset ℕ) (q : ℕ), 0 < q → q ∉ S → log q ≤ 2*(log G)^3 →
    ∀ {Z : Type} [Fintype Z] (A : Sites (𝓞 E) Z (batch G)),
      (∀ σ : E →+* ℂ,
        ‖σ A.delta‖ ≤ (((∏ p ∈ insert q S, p^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) →
    ∀ {β : Type} [Fintype β] {t : Tree β Unit} {I : Sector} (tag : β → Sector),
    depth t ≤ D → Centered (radius G) (rootSector t) → Ordered I t → labels tag t →
    ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
      [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] (Γ : Ctx T P),
      (∃ d : α → ℝ, Tendsto d (u : Filter α) atTop) →
      ∀ s : ℝ, 0 ≤ s →
      ∀ d : LeafData E G tag Γ,
        Packet Γ I (signals (table A.pos A.delta (frame E)) d) t (s*marker G)
          (Erdos366.BaseChange.error u (Fin (batch G) × Index E) t (fun _ => s)
            (cap t G) (slack G)) := by
  obtain ⟨_,_,all⟩ := Erdos366.ReadingGate.reading_substitution E D
  filter_upwards [all C] with G h
  refine ⟨h.1,?_⟩
  intro S q hq ho small Z _ A bd β _ t I tag hd hj ord tags α u T P fp np Γ div s hs d
  rcases d with @⟨M,L,fin,ne,a,hm,ha,hl,f,loc,hz⟩
  let B := table A.pos A.delta (frame E)
  obtain ⟨Y,fy,ny,V,p,v,r,form,layout,typed,bound,pr,fit,go⟩ :=
    h.2 S q hq ho small A bd tag hd hj ord tags M L a hm ha hl
  intro Q fq nq Δ j ext
  let fq' : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite _
  unfold AtZero at hz
  have zero : AtZero Δ (fun i => f i ∘ j i) := hz.ext ext
  obtain ⟨k,sam,run⟩ := go Δ _ (loc.ext ext) zero div
  obtain ⟨Ξ,c,_⟩ := run s hs
  let g := fun l (b : ↥(L l)) (ij : Fin (batch G) × Index E) =>
    (frame E).symm ((M l).mulVec b.val ij.1) ij.2
  obtain ⟨y,hy⟩ := finite_bounds g
  have hx := tagged_inputs tags g hy
  have hG : 4 ≤ log G := h.1.1
  have hS : 1 ≤ slack G := one_le_pow₀ (show 1 ≤ log G by linarith only [hG])
  have hH : 0 ≤ cap t G := by unfold cap marker; positivity
  refine ⟨_,_,_,Ξ,fun i => (k i).run.back,fun i => B ∘ v ∘ (k i).top,
    copy_again B layout ord hx hS hH (loc.ext ext) zero hs sam c.1,
    Set.range (B ∘ v),Set.finite_range _,?_,c.2.2.2.1.map (fun _ => B),
    fun i w => ⟨(k i).top w,rfl⟩,?_⟩
  · filter_upwards [c.2.2.1] with i he
    intro a b e
    exact congrArg B (he e)
  intro F _ _ φ h₀ ha hb
  have hlimit : h₀ * 3^depth t ≤ 3 * (s * cap t G) := by
    unfold cap
    have hh := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 3^depth t by positivity)
    have nn := mul_nonneg ha (show (0:ℝ) ≤ 3^depth t by positivity)
    nlinarith only [hh,nn]
  intro D' _ _ Ω l e w sw
  exact match_shadow layout sam c.1 hS hH ord hx zero hs ha hlimit (ring_rule B φ) e w sw

end
end Erdos366.RemovalGate
