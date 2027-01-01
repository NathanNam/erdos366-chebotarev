import SK1621Reverse
import SK1621One
import SK1618End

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


open WindowPrice
open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 810000
set_option maxRecDepth 13400
local notation "Y₀" => Extra (Padded d)
local notation "N" => Count d
local notation "J₀" => Fin (Fintype.card (Alphabet d ⊕ Y₀))
variable {D₀ B δ : ℝ} {M : Rows d} {q : Fin (Count d) → ℕ}
    {R : Matrix (Fin (Count d)) (Fin (Count d)) (𝓞 E)} {U : Matrix (Fin (Count d)) (Extra (Padded d)) (𝓞 E)}
    {T : Matrix (Fin (Count d) ⊕ (Extra (Padded d))) (Alphabet d ⊕ (Extra (Padded d))) (𝓞 E)}

theorem endpoints1621 (pr : Finset Nat.Primes) (l : ℕ)
    (u : Readings E (Alphabet d ⊕ Y₀) G)
    (hm : Function.Injective M.mulVec) (hq : admissiblePrimes E G q)
    (cert : retained1594 G (scaledMass d) D₀ B δ M q R U T)
    (H : ℝ) (h : Fin N → ℝ) (ha : Antitone h) (hh : ∀ i, h i ≤ H)
    {v : FinPlace E} {κ : ℝ} {Q : TestPrice E} (hp : Q.At v κ)
    (X Y Z : Test E u.env) (hx : Test.Mix (1-1/2) (1/2) X Y Z) :
    let e := index1604 d
    let A := common1616 R U M
    let P := base u pr l
    let hf := Sum.elim h (fun _ : Y₀ => H)
    let hr := Sum.elim (fun i => H-h i) (fun _ : Y₀ => 0)
    let F := P + extension u A hf
    let W := P + extension u A hr
    Q.cost (F+X) ≤ Q.cost F → Q.cost (W+Y) ≤ Q.cost W →
      2 * Q.cost (P + extension u (1 : Matrix (Alphabet d ⊕ Y₀) (Alphabet d ⊕ Y₀) (𝓞 E))
        (fun _ => H/2) + Z) ≤
      Q.cost (P + extension u (pad232 (Equiv.refl (Alphabet d ⊕ Y₀)) M) hf) +
      Q.cost (P + extension u (T.submatrix e.symm id) (levels1606 d e H h)) := by
  intro e A P hf hr F W hX hY
  have hn : ∀ i, R i i ≠ 0 := by
    intro i
    rw [cert.2.2.1 i]
    exact Nat.cast_ne_zero.mpr (hq.2 i).1.ne_zero
  have he : Q.cost (P + extension u (pad232 (Equiv.refl (Alphabet d ⊕ Y₀)) M) hf) =
      Q.cost F := by
    apply hp.cost_congr
    intro V
    unfold F
    rw [Test.read_add, Test.read_add, literalFront1618 u R U M H h cert.2.1 hn ha hh V]
  have hb : Q.cost (P + extension u (T.submatrix e.symm id) (levels1606 d e H h)) =
      Q.cost W := hp.cost_congr fun V => readBack1621 d pr l u cert H h V
  rw [he,hb,← commonOne1621 E (Alphabet d) Y₀]
  exact mixed1620 u R U M H h hm cert.2.1 hn hp P X Y Z hx hX hY

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.endpoints1621
