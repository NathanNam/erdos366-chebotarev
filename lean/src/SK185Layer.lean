import SK185Basis
import SK185Second
import SK185Jets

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ} {x y : E}
    (d : Presentation x y P S L n)

def firstPower185 (m : ℕ) :=
  degree185 3 (Fintype.card (Letters (Padded d) (Coord n S) ⊕ Fin m))

def lastPower185 (m : ℕ) :=
  2*degree185 (2*firstPower185 d m+1)
    (Fintype.card ((Tail (Padded d) (Coord n S) ⊕ Extra (Padded d)) ⊕ Fin m))+1

/-- Both eliminations on the same witness basis. No bound on an
inverse of R, M, or the selected basis occurs in the argument. -/
theorem layer185 {X : ℝ} (hx : 2 ≤ X) (hN : (N:ℝ) ≤ X)
    {p : ℕ} (hs : ∀ z : E, box185 (X^(lastPower185 d N)) z → safe p z)
    (M : Matrix (Fin N) (Letters (Padded d) (Coord n S)) (𝓞 E))
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (U : Matrix (Fin N) (Extra (Padded d)) (𝓞 E))
    (hM : boundedEntries M X) (hR : boundedEntries R X) (hU : boundedEntries U X)
    (q : Fin N → ℕ) (hp : ∀ j, (q j).Prime)
    (hfull : ∀ j, ∀ v : PPlace E (q j),
      fullAt v.val (appendCols ((R*M).submatrix id
        (Sum.inr : Tail (Padded d) (Coord n S) → _)) U))
    (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) (H : ℝ) (h : Fin N → ℝ)
    (ha : StrictAnti h) (hh : ∀ i, 0 < h i ∧ h i < H) :
    oneLayer d p M R U g u a H h := by
  let l := firstPower185 d N
  have hl : 3 ≤ l := degreeBase185 _ _
  have ht : 2*l+1 ≤ lastPower185 d N := by
    unfold lastPower185
    dsimp only [l]
    exact le_trans (degreeBase185 _ (Fintype.card ((Tail (Padded d) (Coord n S) ⊕ Extra (Padded d)) ⊕ Fin N))) (by omega)
  have hu (i j) : box185 (X^3) (U i j : E) :=
    mono185 (fromEntries185 hU i j) (by
      simpa only [pow_one] using pow_le_pow_right₀ (a := X) (by linarith) (show 1 ≤ (3:ℕ) by decide))
  have hw := product185 M R hx hN hM hR
  obtain ⟨v,w,hv,he,hf,hbox⟩ := basis185 (R*M) U (active185 d g u a) H h hx hN 3 hw hu
    (fun z hz => hs z (grow185 hx ht hz)) ha hh
  unfold oneLayer
  rw [jets185]
  refine ⟨v,w,hv,he,hf,fun ord => ?_⟩
  let W := appendCols ((R*M).submatrix id (Sum.inr : Tail (Padded d) (Coord n S) → _)) U
  have hW (i j) : box185 (X^l) (W i j : E) := by
    cases j with
    | inl t => exact grow185 hx hl (hw i (Sum.inr t))
    | inr t => exact grow185 hx hl (hu i t)
  exact second185 hx hN l W hW q hp hfull v hbox hs _ ord

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.firstPower185
#print axioms Erdos366.Skeleton.Neutral.lastPower185
#print axioms Erdos366.Skeleton.Neutral.layer185
