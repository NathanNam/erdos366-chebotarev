import SK1864End
import SK1866End
import SK1627End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  


open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate OAI.NumberTheory.Beal.Profile
attribute [local instance] additive1501 scalar1501
open Global366.GainLink.Packet

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
  (x₀ : Move1493Wide d G cap)
  (q : Array1497Wide d p₀ t W) (r : Array1497Wide d p₀ (x₀::t) W)
  (A : Fin q.p.A → Alphabet d → Cell1504 G δ tag I tree)
  (B : Fin r.p.A → Alphabet d → Cell1504 G δ tag I tree)

variable (pr : Finset Nat.Primes) (C : ℝ) (m s k : ℕ)
set_option maxHeartbeats 1150000
omit [IsGalois ℚ E]

theorem walkStep1867 {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z) {D : ℕ}
    {A₁ : ℝ} (ready : accurate1840 Z C D m s k G A₁)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (hx : (x₀::t).length < G)
    (a : aligned1864 d p₀ t x₀ q r A B pr C m s k hx) :
    let P := (active1507Wide d p₀ t q A).p
    let Q := (active1507Wide d p₀ (x₀::t) r B).p
    ∀ (l : ℕ) (z : ℝ), (0 ≤ z ∧ z ≤ testTop G) →
      ∀ (b : Fin Q.A) (c : Alphabet d), ∃ (u : Fin P.A) (v : Alphabet d),
        chargeWidth228 d P pr l (reserveDepth d p₀ G) u v =
          chargeWidth228 d Q pr l (reserveDepth d p₀ G) b c ∧
        pieceNet228 d P sys pr l z u v ≤ pieceNet228 d Q sys pr l z b c + 5 * (G:ℝ)^(-A₁) := by
  intro P Q l z hz b c
  obtain ⟨e,f,he,hf,_,_,_⟩ := matched1507Wide d p₀ t x₀ q r hx
  suffices answer : ∀ y, ∃ (u : Fin P.A) (v : Alphabet d),
        chargeWidth228 d P pr l (reserveDepth d p₀ G) u v =
          chargeWidth228 d Q pr l (reserveDepth d p₀ G) (f.symm y).1 (f.symm y).2 ∧
        pieceNet228 d P sys pr l z u v ≤
          pieceNet228 d Q sys pr l z (f.symm y).1 (f.symm y).2 + 5 * (G:ℝ)^(-A₁) by
    have sol := answer (f (b,c))
    rw [f.symm_apply_apply] at sol
    exact sol
  rintro ⟨i,j⟩
  let y := (i,j)
  have hw := (alignWords1509Wide d p₀ t x₀ q r hx e f he hf y).1
  have hm := matchedWidth1627 d p₀ pr t (x₀::t)
    (by simp only [List.length_cons] at hx; omega) hx q r _ _ hw l
  have hlink := a e f he hf y.1
  have cost := linkedCost1866 d pr C m s k (prime1498Wide d p₀ t q).p
    (prime1498Wide d p₀ (x₀::t) r).p A B e f y.1 repr ready ht lab hd centered hlink y.2 l z hz
  exact ⟨(e.symm y).1,(e.symm y).2,hm,cost⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.walkStep1867
