import SK1656Order
import SK1642End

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


open Erdos366.QuotientTerm Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 950000
set_option maxRecDepth 16800
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

theorem commonOrder1656 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (r : Run1530 D₀ sys p₀ pr cap Z C shape current G)
    (t : List (Move1493Wide D₀ G cap)) (ht : t.length < G) (j₀ : Fin (G^2))
    (ρ : U₀ ≃ Fin (Fintype.card U₀)) :
    let q := schedule1530 D₀ sys p₀ pr cap Z C shape current r t
    let u := fun j => restrictTo D₀ (q j).p (reduced1633 d Y₀)
    let k := fun j => key1656 D₀ p₀ t (q j)
    ∃ o : cells229 (u j₀) U₀ ≃ Fin (Fintype.card (cells229 (u j₀) U₀)),
      (∀ α i j a b, ρ i < ρ j → o ((α,i),a) < o ((α,j),b)) ∧
      (∀ α i j a, o ((α,i),a) < o ((α,j),a) ↔ ρ i < ρ j) ∧
      ∀ j, u j = u j₀ ∧
        (∀ x y, (k j x.1.1,ρ x.1.2) < (k j y.1.1,ρ y.1.2) → o x < o y) ∧
        ∀ H b : ℝ, Antitone (fun z => (u j).floor (o.symm z).1.1 + H/2 + b) := by
  intro q u k
  obtain ⟨o,rank,ha,hc,he⟩ := array1656 D₀ ρ p₀ t (q j₀) (reduced1633 d Y₀)
  exact ⟨o,hc,he,fun j =>
    ⟨common1642 d sys p₀ pr cap Z C shape current r t ht j₀ j,rank,ha⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.commonOrder1656
