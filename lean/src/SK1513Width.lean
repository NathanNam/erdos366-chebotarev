import SK1509Word
import SK1500End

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


open scoped BigOperators
open Global366.GainLink.Packet

def reserveIndex1513 (w : Fin G → Alphabet d) : Fin (G+1) :=
  ⟨(Finset.univ.filter fun i => w i ∈ zone1497 d).card, by
    apply Nat.lt_succ_of_le
    exact (Finset.card_filter_le ..).trans_eq (Finset.card_univ.trans (Fintype.card_fin G))⟩

omit [IsGalois ℚ E] in
theorem totalWidth1513 (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493 d G cap))
    (q : Array1497 d p₀ t W) (a : Fin q.p.A) (j : Fin G) (c : Alphabet d) :
    W - ((reserveIndex1513 d (put1509 j.val (q.word a) c)).val : ℝ) * reserveDepth d p₀ G =
      q.p.width a + (if c ∈ zone1497 d then -reserveDepth d p₀ G else 0) := by
  have ins := putSum1509 j (q.word a) c
    (fun z => if z ∈ zone1497 d then -reserveDepth d p₀ G else 0)
  rw [q.width,add_assoc,← ins]
  unfold reserveIndex1513
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_neg,sub_eq_add_neg]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reserveIndex1513
#print axioms Erdos366.Skeleton.Neutral.totalWidth1513
