import SK1635Labels
import SK1635Silent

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


open Erdos366.QuotientTerm
open Global366.GainLink.Packet
omit [IsGalois ℚ E]
set_option maxHeartbeats 1800000
set_option maxRecDepth 18500

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)
    (r : Run1530 d sys p₀ pr cap Z C shape current G)
    (t : List (Move1493Wide d G cap)) (ht : t.length < G) (j j' : Fin (G^2))

include ht in
theorem context1635 {I : Type} [Fintype I] (i : I → Alphabet d)
    (hi : ∀ c, ∃ b, i c = Sum.inr b) :
    restrictTo d (schedule1530 d sys p₀ pr cap Z C shape current r t j).p i =
      restrictTo d (schedule1530 d sys p₀ pr cap Z C shape current r t j').p i := by
  let p := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
  let q := (schedule1530 d sys p₀ pr cap Z C shape current r t j').p
  have old : q.old = p.old := funext
    (prior1635 d sys p₀ pr cap Z C shape current r t ht j' j)
  have same : q = {p with κ₀ := q.κ₀, pos := q.pos, old := q.old} := rfl
  change restrictTo d p i = restrictTo d q i
  rw [same,old]
  exact (silent1635 d p i hi q.κ₀ q.pos).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.context1635
