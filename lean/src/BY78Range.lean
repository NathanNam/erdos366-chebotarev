import BY78Actual
namespace Erdos366.LiteralGate
noncomputable section
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate
open Erdos366.JointGate (Aligned)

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


open Erdos366.AgreeGate (Batch)
open Erdos366.ImageGate Erdos366.SameGate
variable {β : Type}
open Erdos366.SameGate

open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open OAI.NumberTheory.Transcendence.Arith

variable (E : Type) [Field E] [NumberField E]


variable {F : Type} [Field F] [NumberField F]

def SaturatedRange [Fintype β] (P : WindowPrice.System F) (a : ℝ) (t : Tree β Unit) (S : Finset ℕ) (u : Tree β Unit) (D : ℕ) (K : ℝ) (d₀ p G : ℕ) (hb : 0 < batch G) :=
  let c := share u
  let s := Places E (insert p S)
  let b := batch G
  let d := digits (finrank ℚ E) d₀ G
  ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
    (∀ σ : E →+* ℂ, ‖σ δ‖ ≤ (((∏ q ∈ insert p S, q^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) ∧
    Prepared (actual s hb δ h) ∧
    ∃ M : β → Matrix (Fin b) (Fin b) (𝓞 E),
      (∀ l i j (σ : E →+* ℂ), ‖σ (M l i j)‖ ≤ exp (3*(log G)^3)) ∧
      (∀ l i j (σ : E →+* ℂ), log (max 1 ‖σ (M l i j)‖) ≤ 3*(log G)^3) ∧
      ∀ j : ℕ, j ≤ G →
        let H := sourceH S p d₀ (x d₀ p G) (y d₀ G) j
        ∃ (L : β → Set (Fin b → 𝓞 E)) (n : β → ↥s → ℕ),
          (∀ l v, (n l v : ℝ) = c l * lengths s H p b d v) ∧
          Labels (actual s hb δ h) M L n ∧
          Erdos366.RawPacket.halves n u (lengths s H p b d) ∧
          Erdos366.RawPacket.total n u = lengths s H p b d ∧
          ((∀ l, occurs l u) →
            Determines (ports (A := fun l => ↥(L l))
              (fun l a (ij : Fin b × Erdos366.ShadowField.Index E) =>
                (Erdos366.ShadowField.frame E).symm ((M l).mulVec a.val ij.1) ij.2)) u) ∧
          (∀ l, LogPrices E (c l * reserved S (finrank ℚ E) d₀ p G j) (log G) (L l)) ∧
          Aligned (outline t) (Erdos366.SiteGate.offset G) (rootSector u)
            (lengths s H p b d) (sectorOf u) n u ∧
          (∑ l, log (Nat.card ↥(L l)) = (b:ℝ)*finrank ℚ E*reserved S (finrank ℚ E) d₀ p G j) ∧
          (∀ v, fraction (finrank ℚ E) * (b:ℝ) ≤ lengths s H p b d v) ∧
          (∀ v, (lengths s H p b d v:ℝ) ≤ ceiling G) ∧
          ∃ (_ : ∀ l, Fintype ↥(L l)) (_ : ∀ l, Nonempty ↥(L l)),
            Billed (actual s hb δ h) D M L Erdos366.ShadowAngles.ambient u (sectorOf u)
              (reserved S (finrank ℚ E) d₀ p G j +
               lossFactor (nodes u) (finrank ℚ E) K S * (log G)^5) (∀ l, occurs l u) ∧
            Saturated P a (actual s hb δ h) D M L Erdos366.ShadowAngles.ambient u (sectorOf u)
              (reserved S (finrank ℚ E) d₀ p G j +
               lossFactor (nodes u) (finrank ℚ E) K S * (log G)^5)
              (lengths s H p b d) (reserved S (finrank ℚ E) d₀ p G j)

theorem all_widths [Fintype β] {P : WindowPrice.System F} {a : ℝ}
    {t u : Tree β Unit} {S : Finset ℕ} {D G d₀ p : ℕ} {K : ℝ} {hb : 0 < batch G}
    (hg : 4 ≤ log G) (hd : depth u ≤ D)
    (hj : Centered (radius G) (rootSector u)) (ht : Ordered Erdos366.ShadowAngles.ambient u)
    (matched : Matches (exp (-((log G)^4))) t u) (sep : Separate u)
    (s : LowerRange E P a t S u D K d₀ p G hb) :
    SaturatedRange E P a t S u D K d₀ p G hb := by
  obtain ⟨δ,one,bd,prep,M,hm,hm',data⟩ := s
  refine ⟨δ,one,bd,prep,M,hm,hm',?_⟩
  intro j hj' H
  obtain ⟨L,n,len,lab,half,tot,det,lp,q,vol,lo,hi,fi,ne,built,table⟩ := data j hj'
  exact ⟨L,n,len,lab,half,tot,det,lp,q,vol,lo,hi,fi,ne,built,
    on_table hg hd hj ht q.2.1 (leaf_mass matched hj) sep lp table⟩

end
end Erdos366.LiteralGate
