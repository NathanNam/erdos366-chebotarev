import SK1635End
import SK1633End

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
open scoped NumberField BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 540000
set_option maxRecDepth 17500
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀
local notation "IdU" => (1 : Matrix U₀ U₀ (𝓞 E))

theorem common1642 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (r : Run1530 D₀ sys p₀ pr cap Z C shape current G)
    (t : List (Move1493Wide D₀ G cap)) (ht : t.length < G) (j₀ : Fin (G^2)) :
    let q := schedule1530 D₀ sys p₀ pr cap Z C shape current r t
    let u₀ := restrictTo D₀ (q j₀).p (reduced1633 d Y₀)
    ∀ j : Fin (G^2), restrictTo D₀ (q j).p (reduced1633 d Y₀) = u₀ := by
  intro q u₀ j
  refine context1635 D₀ sys p₀ pr cap Z C shape current r t ht j j₀ (reduced1633 d Y₀) ?_
  rintro (c|b)
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.common1642
