import SK1066End
import SK923End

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


open Real Finset Sensor Erdos366.Change Erdos366.Sim Erdos366.Noise Erdos366.Chain
open Erdos366.Head WindowPrice PowerPrice Matrix
variable {H D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Link H D)} {e : D → H}
    (hb : Function.Bijective (Erdos366.Affine.label bs e)) (l : ℕ → D → ℝ)
set_option maxHeartbeats 1200000
set_option maxRecDepth 36000

def debit1067 (I : Sector) (ρ : H → ℝ) :=
  ∑ i, ∑ k : Fin (bs.length+1), (I.mass / l k.val i) * track691 bs e ρ i k

theorem correction1067 (I : Sector) (ρ : H → ℝ) (κ A : ℝ) :
    I.mass * (A - ∑ k : Fin (bs.length+1), ∑ i, (κ * track691 bs e ρ i k)/l k.val i) =
      I.mass * A - κ * debit1067 (bs:=bs) (e:=e) l I ρ := by
  rw [mul_sub,radii1039 I (fun k : Fin (bs.length+1) => l k.val)
    (fun k i => track691 bs e ρ i k) κ]
  unfold debit1067
  rw [Finset.sum_comm]

theorem balance1067 {Y : Type} [Fintype Y] (I : Sector) (ρ : H → ℝ)
    (x : ℕ → Y → D → ℂ) (α κ A : ℝ) :
    let p := fun j i => I.mass / l j i
    let raw := ((∑ i, p bs.length i) + 2 * ((signals (fun a j => x j a) 0 (nodeKey bs e)
      (nodeKey_injective bs e hb) bs).map nodeB).sum) / 2
    κ * (raw + ∑ i, p 0 i * lossRate α) +
      I.mass * (A - ∑ k : Fin (bs.length+1), ∑ i, (κ * track691 bs e ρ i k)/l k.val i) =
      κ * net923 p α x hb ρ + I.mass * A := by
  intro p raw
  rw [correction1067]
  change κ * (raw + ∑ i, p 0 i * lossRate α) + (I.mass * A - κ * debit1067 (bs:=bs) (e:=e) l I ρ) =
    κ * (raw - debit1067 (bs:=bs) (e:=e) l I ρ + ∑ i, p 0 i * lossRate α) + I.mass * A
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.debit1067
#print axioms Erdos366.Skeleton.Neutral.correction1067
#print axioms Erdos366.Skeleton.Neutral.balance1067
