import SK1532End
import SK1533End
import SK1534End
import SK1529Scope
import SK1497Arrays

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
open Module Global366.GainLink.Packet WindowPrice
set_option maxHeartbeats 9200000
set_option maxRecDepth 22000

omit [IsGalois ℚ E] in
theorem wordsLower1535 (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ)
    (hp : splitSequence E pr p₀) :
    ∀ᶠ G : ℕ in atTop,
      let s := Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr))
      let d₀ := denom1514 d
      let x₀ := Erdos366.WidthRange.x d₀ (p₀ G) G
      let y₀ := Erdos366.WidthRange.y d₀ G
      let r := Erdos366.LeafScale.digits (finrank ℚ E) d₀ G
      ∀ (hb : 0 < batch G) (δ : 𝓞 E) (hδ : ∀ v ∈ s, OneStep v δ) {cap : ℝ}
        (t : List (Move1493Wide d G cap)) (u : Array1497Wide d p₀ t (baseWidth1514 d pr p₀ G))
        (a : Fin u.p.A) (j : Fin G) (c : Alphabet d),
        let i := (reserveIndex1513 d (put1509 j.val (u.word a) c)).val
        let H := sourceH (primes1514 pr) (p₀ G) d₀ x₀ y₀ i
        let A := actual s hb δ hδ
        let n := Erdos366.BatchGate.lengths s H (p₀ G) (batch G) r
        let Q := Batch (localData A) n
        let q := fun x => reduction A n (vector (batch G) δ x)
        ∀ (code : Q → 𝓞 E) (ε : ℝ),
          sys.C.cost (tapped d u.p a c) +
            (capWindows d u.p u.p.κ₀ u.p.pos (now d u.p c) + capWindows d u.p 1 one_pos (u.p.old a)) * batch G +
            u.p.out.mass * (G:ℝ)^250 * Real.log (Nat.card Q) -
            (batch G:ℝ) * u.p.out.mass * ε ≤ sys.C.cost (paid266 d u.p a c q code) →
          ∀ l ≤ G^40, ∀ z : ℝ, z ≤ (G:ℝ)^250 →
            z * chargeWidth228 d u.p pr l (reserveDepth d p₀ G) a c - ε ≤
              pieceNet228 d u.p sys pr l z a c := by
  filter_upwards [transferBounds1534 d pr p₀ hp] with G transfer
  intro s d₀ x₀ y₀ r hb δ hδ cap t u a j c i H A n Q q code ε hs l hl z hz
  obtain ⟨_,hr,prime,split,out,over,hx,allH⟩ := transfer
  obtain ⟨hH,cover,_,dvd⟩ := allH i
  let : Fact (p₀ G).Prime := ⟨prime⟩
  obtain ⟨f,hf,hq⟩ := rawPrefix1532 s hb hr δ hδ hH cover over split (dvd l hl)
  refine lower266 d u.p a c sys pr l q code f hf hq (reserveDepth d p₀ G) ε ?_ hs hz
  -- Only the width and the word enter the volume computation. The price,
  -- output, markers and saturation above are still those of the actual u.
  let t₀ : List (Move1493 d G cap) := []
  let v := install1497 d p₀ t₀ (baseWidth1514 d pr p₀ G) u.p u.word
  have he : u.p.width a = v.p.width a := u.width a
  rw [he]
  exact wordSize1533 d pr p₀ prime out split hx hb δ hδ t₀ v a j c

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.wordsLower1535
