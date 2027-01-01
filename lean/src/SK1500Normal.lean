import SK1500Budget
import SK1499End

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

def raw1500 (u : Alphabet d × J → ℝ) (i : Alphabet d) :=
  Erdos366.BillIdentity.netCost sys.C (bkg1500 d p e i)
    (signals1500 d p e g pr l u i) (marks1500 d p e i) (normalizer (XZ d p))

omit [IsGalois ℚ E] in
theorem table1500 (u : Alphabet d × J → ℝ) (i : Alphabet d) :
    low1499 d p e pr l i + localRows1499 d p e g u i =
    bkg1500 d p e i + signals1500 d p e g pr l u i := by
  simp only [low1499,bkg1500,signals1500,piecePrior228,map_add,Finset.sum_add_distrib]
  ac_rfl

omit [IsGalois ℚ E] in
theorem fee1500 (u : Alphabet d × J → ℝ) (i : Alphabet d) :
    cost1499 d p e g sys pr l u i =
    raw1500 d p e g sys pr l u i - prefix1500 E pr l G := by
  have hn : 0 < normalizer (XZ d p) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr p.many) (batch_pos G)) p.out.mass_pos
  unfold cost1499 raw1500 Erdos366.BillIdentity.netCost
  rw [table1500,offsets1500]
  field_simp
  ring

omit [IsGalois ℚ E] in
theorem decompose1500 (hr : reads1498 (XZ d p) M (reserveOrder187 d).symm e g) :
    value228 (XZ d p) sys pr l M (debit228 d p id sys pr l) (fun z => p.floor z.1 + h z.2) =
      (∑ i, raw1500 d p e g sys pr l (atDepth1499 d p e h) i) -
        (Count d:ℝ) * prefix1500 E pr l G := by
  rw [splitNet1499 d p e g M h sys pr l hr]
  simp only [fee1500,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Count]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw1500
#print axioms Erdos366.Skeleton.Neutral.table1500
#print axioms Erdos366.Skeleton.Neutral.fee1500
#print axioms Erdos366.Skeleton.Neutral.decompose1500
