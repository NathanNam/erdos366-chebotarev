import SK1535End
import SK1529End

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


open Erdos366.RingGate Erdos366.BatchGate Erdos366.AgreeGate Erdos366.MomentProof
open scoped NumberField
open Module Global366.GainLink.Packet

omit [IsGalois ℚ E] in
theorem code1541 (Q : Type) [Finite Q] : ∃ f : Q → 𝓞 E, Function.Injective f := by
  let := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  refine ⟨fun z => ((e z).val : 𝓞 E), ?_⟩
  intro a b he
  exact e.injective (Fin.ext (Nat.cast_injective (R := 𝓞 E) he))

omit [IsGalois ℚ E] in
theorem wideVolume1541 (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ)
    (hp : (p₀ G).Prime) (out : p₀ G ∉ primes1514 pr) (split : Erdos366.BatchGate.Split E (p₀ G))
    (hx : G ≤ Erdos366.WidthRange.x (denom1514 d) (p₀ G) G)
    (hb : 0 < batch G) (δ : 𝓞 E) (hδ : ∀ v ∈ Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr)), OneStep v δ)
    {cap : ℝ} (r : List (Move1493Wide d G cap)) (q : Array1497Wide d p₀ r (baseWidth1514 d pr p₀ G))
    (l : Fin q.p.A) (j : Fin G) (c : Alphabet d) :
    let s := Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr))
    let d₀ := denom1514 d
    let x₀ := Erdos366.WidthRange.x d₀ (p₀ G) G
    let y₀ := Erdos366.WidthRange.y d₀ G
    let digits := Erdos366.LeafScale.digits (finrank ℚ E) d₀ G
    let i := (reserveIndex1513 d (put1509 j.val (q.word l) c)).val
    let H := sourceH (primes1514 pr) (p₀ G) d₀ x₀ y₀ i
    Real.log (Nat.card (Batch (localData (actual s hb δ hδ)) (Erdos366.BatchGate.lengths s H (p₀ G) (batch G) digits))) =
      (batch G:ℝ) * finrank ℚ E *
        (q.p.width l + if c ∈ zone1497 d then -reserveDepth d p₀ G else 0) := by
  intro s d₀ x₀ y₀ digits i H
  let t : List (Move1493 d G cap) := []
  let u := install1497 d p₀ t (baseWidth1514 d pr p₀ G) q.p q.word
  refine (wordSize1533 d pr p₀ hp out split hx hb δ hδ t u l j c).trans ?_
  apply congrArg ((batch G:ℝ) * finrank ℚ E * ·)
  exact (reserveWord1533 d p₀ t u l j c).symm.trans (totalWidth1513Wide d p₀ r q l j c)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.code1541
#print axioms Erdos366.Skeleton.Neutral.wideVolume1541
