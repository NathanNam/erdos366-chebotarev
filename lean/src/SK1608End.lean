import SK1604End
import SK1605End
import SK1607End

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1350000
set_option maxRecDepth 13400
local notation "Y₀" => Extra (Padded d)
local notation "N" => Count d
local notation "J₀" => Fin (Fintype.card (Alphabet d ⊕ Y₀))
variable {D₀ B δ : ℝ} {M : Rows d} {q : Fin (Count d) → ℕ}
    {R : Matrix (Fin (Count d)) (Fin (Count d)) (𝓞 E)} {U : Matrix (Fin (Count d)) (Extra (Padded d)) (𝓞 E)}
    {T : Matrix (Fin (Count d) ⊕ (Extra (Padded d))) (Alphabet d ⊕ (Extra (Padded d))) (𝓞 E)}

theorem reverseFee1608 (hq : admissiblePrimes E G q)
    (cert : retained1594 G (scaledMass d) D₀ B δ M q R U T)
    (hδ : 0 ≤ δ) (H : ℝ) (h : Fin N → ℝ) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ H)
    (b : ℝ) :
    let e := index1604 d
    let s : Alphabet d → ℝ := factors (scaledMass d) D₀
    let V := T.submatrix e.symm id
    let k := levels1606 d e H h
    (∑ j, k j * (b + gamma V (Sum.elim s (fun _ => 1)) (· < ·) j -
      discount212 d.mesh (Fintype.card L) (Sum.elim (marks242 d) (fun _ => 0)) V j)) ≤
    (∑ i, (H-h i) * (b + (gamma M s (· < ·) i +
      (Module.finrank ℚ E:ℝ) * Real.log (q i)))) + (N:ℝ) * (H * δ) := by
  intro e s V k
  let A := appendCols (R * M) U
  let w : Alphabet d ⊕ Y₀ → ℝ := Sum.elim s (fun _ => 1)
  have hx := cert.2.2.2.2.2.2
  have price := debit1607 d e H h b (gamma V w (· < ·))
    (discount212 d.mesh (Fintype.card L) (Sum.elim (marks242 d) (fun _ => 0)) V)
    (gamma A w (fun j i => i < j))
    (reverseLength1605 d e T (left1604 d) (apart1604 d) A hx.1 w)
    (fromRetained1604 d hq cert)
  exact price.trans_le (debitBound1607 d H h _ _ b δ hh hδ hx.2.1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reverseFee1608
