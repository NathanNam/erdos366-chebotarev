import SK141Jets
import SK141Reserve
import SK141Tests
import CV11Dilation

/-! Two open restricted statements. Inside either one, all the
observations at G are determined by one plan, before any tests. -/
namespace Erdos366.Skeleton.Calibration
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open Erdos366.Skeleton.Depths
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 9200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
open Erdos366.BatchGate
attribute [local instance] Erdos366.Columns.library_profiles

/-- Keep the actual witnesses from PacketCosts.from_sheet, including
the warm identity that PacketCosts.live no longer exposes. -/
def paired (sys : WindowPrice.System E) : Prop :=
  ∃ (U : Gauss.System (algebraMap E (AlgebraicClosure E))) (Z : Gauss.Zoom U)
    (v : FinPlace E), Z.WindowProtocol ∧ Erdos366.PacketCosts.Represents sys (Z.coldLab v) ∧
      sys.W = (Erdos366.PacketCosts.realFrame Z v).W ∧ sys.v₀ = v ∧
      ∀ g : WindowPrice.Factor, (WindowPrice.Pool.frozen Z v g).testPrice.SameTaps sys.C

def splitSequence (E : Type) [Field E] [NumberField E]
    (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ) : Prop :=
  Tendsto (fun G : ℕ => Real.log (p₀ G) / (Real.log G)^3) atTop (𝓝 1) ∧
    ∀ᶠ G : ℕ in atTop, (p₀ G).Prime ∧ Split E (p₀ G) ∧ ∀ b ∈ pr, p₀ G ≠ b.val

def common [IsGalois ℚ E] (sys : WindowPrice.System E) (pr : Finset Nat.Primes)
    (q : ∀ G : ℕ, Plan d G) : Prop :=
  geometry d q ∧ priorReserve d sys pr q ∧
    ∀ᶠ G : ℕ in atTop, jetSupply d (first d (q G)) (q G).κ₀
      (own d (q G)) (currentOnly d (q G))

/-- Spectral 11118–11133. One copy, C = 1, only padded presentations. -/
def basis721 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ (pr : Finset Nat.Primes) (cap : ℝ), 0 < cap →
    ∃ sys : WindowPrice.System E, paired sys ∧
    ∃ (p₀ : ℕ → ℕ) (q : ∀ G : ℕ, Plan d G), splitSequence E pr p₀ ∧
      common d sys pr q ∧ costClause d sys p₀ pr cap (fun G => XZ d (q G))

/-- Spectral 8775–8831. One choice for all five parts. -/
def calibration74 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ rows : Matrix (Padded d) (Coord n S) (𝓞 E), rowConditions d rows →
    ∀ (xOrd : Padded d ≃ Fin (Fintype.card (Padded d)))
      (yOrd : Coord n S ≃ Fin (Fintype.card (Coord n S)))
      (pr : Finset Nat.Primes) (cap : ℝ), 0 < cap →
    ∃ sys : WindowPrice.System E, paired sys ∧
    ∃ q : ∀ G : ℕ, Plan d G, common d sys pr q ∧
      tests d rows xOrd yOrd sys pr cap (fun G => XZ d (q G)) (fun G => first d (q G))

end
end Erdos366.Skeleton.Calibration
