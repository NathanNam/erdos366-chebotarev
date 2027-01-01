import SK1609Mean
import SK1608End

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

theorem reverseCost1609 (sys : WindowPrice.System E) (pr : Finset Nat.Primes)
    (u : Readings E (Alphabet d ⊕ Y₀) G) (hg : 0 < G) (hB : B ≤ (G:ℝ))
    (hq : admissiblePrimes E G q)
    (cert : retained1594 G (scaledMass d) D₀ B δ M q R U T)
    (hδ : 0 ≤ δ) {H cap : ℝ} (hH : 0 ≤ H) (hcap : H ≤ cap)
    (h : Fin N → ℝ) (ha : Antitone h) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ H) {ε : ℝ}
    (upper : ∀ M : Matrix J₀ (Alphabet d ⊕ Y₀) (𝓞 E), Function.Bijective M.mulVec →
      boundedEntries M (Real.exp ((G:ℝ)^4)) →
      ∀ h : J₀ → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
      let s : Alphabet d → ℝ := factors (scaledMass d) D₀
      (prefixMean G fun l => increment u sys pr l M h -
        ∑ i, h i * (fee u pr l + gamma M (Sum.elim s (fun _ => 1)) (· < ·) i -
          discount212 d.mesh (Fintype.card L) (Sum.elim (marks242 d) (fun _ => 0)) M i)) ≤ ε) :
    let e := index1604 d
    let s : Alphabet d → ℝ := factors (scaledMass d) D₀
    (prefixMean G fun l => increment u sys pr l (T.submatrix e.symm id) (levels1606 d e H h) -
      ∑ i, (H-h i) * (fee u pr l + (gamma M s (· < ·) i +
       (Module.finrank ℚ E:ℝ) * Real.log (q i)))) ≤ ε + (N:ℝ) * (H * δ) := by
  intro e s
  obtain ⟨bij,bound⟩ := test1606 d e T hB cert.2.2.2.2.1 cert.2.2.2.2.2.1
  obtain ⟨anti,ran,_⟩ := ordered1606 d e (left1604 d) (apart1604 d) hH hcap h ha hh
  have cost := upper _ bij bound _ anti ran
  refine changeMean1609 hg _ _ ?_ cost
  intro l
  have he := reverseFee1608 d hq cert hδ H h hh (fee u pr l)
  exact (show ∀ a b c k : ℝ, b ≤ c + k → a - c ≤ a - b + k from
    by intros; linarith) _ _ _ _ he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reverseCost1609
