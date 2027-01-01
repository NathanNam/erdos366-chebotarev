import CK11Packet
import CK11Rates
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

/-- The same joint context is used for both removals. Each test must be
available on the retained side. Its price can see the entire retained
assignment, with no bound on the number of taps or the number of packets. -/
theorem two_orders (E : Type) [Field E] [NumberField E] (D : ℕ) (C : ℝ) :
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
      ∀ {κ : Type} [Fintype κ] [Nonempty κ] (old new : κ → LeafData E G tag Γ),
      let R := Extension (batch G) A.delta
      let B := table A.pos A.delta (frame E)
      ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
        (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (y : κ → ∀ i, Q i → R)
        (V : α → Type) (_ : ∀ i, Finite (V i)) (_ : ∀ i, Nonempty (V i))
        (Ξ : Ctx T V) (k : ∀ i, V i → P i) (z : κ → ∀ i, V i → R)
        (W : α → Type) (_ : ∀ i, Finite (W i)) (_ : ∀ i, Nonempty (W i))
        (Ω : Ctx T W) (r : ∀ i, W i → Q i) (v : ∀ i, W i → V i),
        Γ.Ext Δ j ∧ Γ.Ext Ξ k ∧ Δ.Ext Ω r ∧ Ξ.Ext Ω v ∧
        (∀ᶠ i in u, FibreSquare (Δ.A i) (Ξ.A i) (Ω.A i) (j i) (k i) (r i) (v i)) ∧
        (∀ a, Shadow Δ I (fun n i => signals B (old a) n i ∘ j i) t (s*marker G) (y a) ∧
          Shadow Ω I (fun n i => signals B (old a) n i ∘ j i ∘ r i)
            t (s*marker G) (fun i => y a i ∘ r i)) ∧
        (∀ a, Shadow Ξ I (fun n i => signals B (new a) n i ∘ k i) t (s*marker G) (z a) ∧
          Shadow Ω I (fun n i => signals B (new a) n i ∘ k i ∘ v i)
            t (s*marker G) (fun i => z a i ∘ v i)) ∧
        Charges κ t G s C Δ Ω r ∧ Charges κ t G s C Ξ Ω v := by
  filter_upwards [packets E D C] with G h
  refine ⟨h.1,?_⟩
  intro S q hq ho small Z _ A bd β _ t I tag hd hj ord tags α u T P fp np Γ div s hs
    κ fk nk old new R B
  have build := h.2 S q hq ho small A bd tag hd hj ord tags Γ div s hs
  obtain ⟨Q,fq,nq,Δ,j,y,p,x⟩ := assemble_side (fun a => build (old a)) Finset.univ
  obtain ⟨V,fv,nv,Ξ,k,z,q',w⟩ := assemble_side (fun a => build (new a)) Finset.univ
  obtain ⟨W,fw,nw,Ω,r,v,cr,cv,sq⟩ := join_replays p q'
  have hk : Fintype.card (Fin (batch G) × Index E) = batch G * finrank ℚ E := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact congrArg (batch G * ·)
      ((finrank_eq_card_chooseBasisIndex ℤ (𝓞 E)).symm.trans (RingOfIntegers.rank E))
  refine ⟨_,_,_,Δ,j,y,_,_,_,Ξ,k,z,_,_,_,Ω,r,v,p.1,q'.1,cr.extension,cv.extension,sq,?_,?_,
    charges finrank_pos A.pos hd hj hk hs h.1 cr,charges finrank_pos A.pos hd hj hk hs h.1 cv⟩
  · intro a
    exact ⟨x a (Finset.mem_univ a),keep_shadow (x a (Finset.mem_univ a)) cr.extension⟩
  · intro a
    exact ⟨w a (Finset.mem_univ a),keep_shadow (w a (Finset.mem_univ a)) cv.extension⟩

end
end Erdos366.RemovalGate
