import CL11Alphabet
import CL11Lift
import CL11Exact
import CL11Floor
import CL11Unit
namespace Erdos366.DigitPrice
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
open Erdos366.RemovalGate

/-- Install the original packets before choosing any multiplier. Keep
that installation times the fresh digits while installing the enlarged
packets. Both removal estimates and the exact digit bill use that same
product and one common extension. -/
theorem digit_price (E : Type) [Field E] [NumberField E] (D : ℕ) (C : ℝ) :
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
      ∀ {κ : Type} [Fintype κ] [Nonempty κ] (old : κ → LeafData E G tag Γ),
      let R := Extension (batch G) A.delta
      let B := table A.pos A.delta (frame E)
      ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
        (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (y : κ → ∀ i, Q i → R),
        Γ.Ext Δ j ∧
        (∀ a, Shadow Δ I (fun n i => signals B (old a) n i ∘ j i) t (s*marker G) (y a)) ∧
        ∀ p : β → Multiplier E,
        let K := fun l => Residue (p l)
        let U := Box κ (batch G) K
        let F := zeroDigits T κ (batch G) tag K
        let J := fun i => Prod.map (j i) (@id U)
        (∀ h : ℝ, digitAmount κ (batch G) tag K h /
            ((Fintype.card κ : ℝ) * batch G * (rootSector t).mass) =
          h * ∑ l, ((tag l).mass / (rootSector t).mass) * log (Fintype.card (K l))) ∧
        ∃ (new : κ → LeafData E G tag (Γ.prod F))
          (V : α → Type) (_ : ∀ i, Finite (V i)) (_ : ∀ i, Nonempty (V i))
          (Ξ : Ctx T V) (k : ∀ i, V i → P i × U) (z : κ → ∀ i, V i → R)
          (W : α → Type) (_ : ∀ i, Finite (W i)) (_ : ∀ i, Nonempty (W i))
          (Ω : Ctx T W) (r : ∀ i, W i → Q i × U) (v : ∀ i, W i → V i),
          (∀ a, Expanded p a (old a) (new a)) ∧
          (Γ.prod F).Ext (Δ.prod F) J ∧ (Γ.prod F).Ext Ξ k ∧
          (Δ.prod F).Ext Ω r ∧ Ξ.Ext Ω v ∧
          (∀ᶠ i in u, FibreSquare ((Δ.prod F).A i) (Ξ.A i) (Ω.A i) (J i) (k i) (r i) (v i)) ∧
          (∀ a, Shadow (Δ.prod F) I (fun n i => signals B (old a) n i ∘ j i ∘ Prod.fst)
              t (s*marker G) (fun i => y a i ∘ Prod.fst) ∧
            Shadow Ω I (fun n i => signals B (old a) n i ∘ j i ∘ Prod.fst ∘ r i)
              t (s*marker G) (fun i => y a i ∘ Prod.fst ∘ r i)) ∧
          (∀ a, Shadow Ξ I (fun n i => signals B (new a) n i ∘ k i) t (s*marker G) (z a) ∧
            Shadow Ω I (fun n i => signals B (new a) n i ∘ k i ∘ v i)
              t (s*marker G) (fun i => z a i ∘ v i)) ∧
          Charges κ t G s C (Δ.prod F) Ω r ∧ Charges κ t G s C Ξ Ω v ∧
          Account κ t G s C tag K Δ Ω r := by
  filter_upwards [packets E D C] with G h
  refine ⟨h.1,?_⟩
  intro S q hq ho small Z _ A bd β _ t I tag hd hj ord tags α u T P fp np Γ div s hs
    κ fk nk old R B
  have build := h.2 S q hq ho small A bd tag hd hj ord tags Γ div s hs
  obtain ⟨Q,fq,nq,Δ,j,y,u₀,x⟩ := assemble_side (fun a => build (old a)) Finset.univ
  refine ⟨_,_,_,Δ,j,y,u₀.1,fun a => x a (Finset.mem_univ a),?_⟩
  intro p K U F J
  have hm : 0 < (rootSector t).mass := by
    by_contra! hle
    have h0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 4 by norm_num) hle)
      (Real.exp_pos (2*(Real.log (G:ℝ))^4)).le
    exact (not_lt_of_ge h0) (lt_of_lt_of_le zero_lt_one (root_lower hj))
  refine ⟨fun h => normalized_digits κ A.pos tag K h hm,?_⟩
  choose new affineOK using fun a => make_change p a (old a)
  have build' := h.2 S q hq ho small A bd tag hd hj ord tags (Γ.prod F) div s hs
  obtain ⟨V,fv,nv,Ξ,k,z,q',w⟩ := assemble_side (fun a => build' (new a)) Finset.univ
  have u₁ := independent_replay u₀ F
  obtain ⟨W,fw,nw,Ω,r,v,cr,cv,sq⟩ := join_replays u₁ q'
  have hk : Fintype.card (Fin (batch G) × Index E) = batch G * finrank ℚ E := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact congrArg (batch G * ·)
      ((finrank_eq_card_chooseBasisIndex ℤ (𝓞 E)).symm.trans (RingOfIntegers.rank E))
  have billed := charges finrank_pos A.pos hd hj hk hs h.1 cr
  refine ⟨new,_,_,_,Ξ,k,z,_,_,_,Ω,r,v,affineOK,u₁.1,q'.1,cr.extension,cv.extension,sq,
    ?_,?_,billed,charges finrank_pos A.pos hd hj hk hs h.1 cv,charge_digits billed⟩
  · intro a
    have o := keep_shadow (x a (Finset.mem_univ a)) (Δ.prod_ext_left F)
    exact ⟨o,keep_shadow o cr.extension⟩
  · intro a
    have e := w a (Finset.mem_univ a)
    exact ⟨e,keep_shadow e cv.extension⟩

end
end Erdos366.DigitPrice
