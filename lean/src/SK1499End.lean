import SK1499Rows
import SK1499Iso
import SK1499Prior
import SK1499Debt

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
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

open WindowPrice
variable (p : Plan d G) {J : Type} [Fintype J]
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (g : J → J → 𝓞 E)
  (M : Rows d) (h : Fin (Count d) → ℝ)

variable (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)

def cost1499 (u : Alphabet d × J → ℝ) (i : Alphabet d) :=
  (sys.C.cost (low1499 d p e pr l i + localRows1499 d p e g u i) -
    groupDebt1499 d p e sys pr l i) / normalizer (XZ d p)

omit [IsGalois ℚ E] in
theorem splitNet1499 (hr : reads1498 (XZ d p) M (reserveOrder187 d).symm e g) :
    value228 (XZ d p) sys pr l M (debit228 d p id sys pr l)
      (fun z => p.floor z.1 + h z.2) =
      ∑ i, cost1499 d p e g sys pr l (atDepth1499 d p e h) i := by
  let T := fun i => low1499 d p e pr l i + localRows1499 d p e g (atDepth1499 d p e h) i
  have ht : prior228 (XZ d p) pr l + extension (XZ d p) M h =
      ∑ i, pull1499 d p e i (T i) := by
    rw [priorGroups1499 d p e pr l,splitTaps1499 d p e g M h hr,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (map_add _ _ _).symm
  change sys.C.cost (prior228 (XZ d p) pr l + extension (XZ d p) M h) /
    normalizer (XZ d p) - debit228 d p id sys pr l = _
  rw [ht,groupCost1499 d p e sys T]
  exact groupNet1499 d p e sys pr l (fun i => sys.C.cost (T i))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cost1499
#print axioms Erdos366.Skeleton.Neutral.splitNet1499
