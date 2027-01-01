import SK1713End
import SK1662End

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


open WindowPrice Global366.GainLink.Packet Erdos366.Raise
open scoped BigOperators NumberField
set_option maxHeartbeats 1150000
set_option maxRecDepth 13000
omit [IsGalois ℚ E]
variable {C D A B J K : Type} [Fintype C] [Fintype D] [Fintype A] [Fintype B]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype K]
    (r : J → Readings E C G) (t : Readings E D G) (pr : Finset Nat.Primes) (l : ℕ)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    (M : J → Matrix A C (𝓞 E)) (h : A → ℝ) (R : J → Matrix B C (𝓞 E)) (k : B → ℝ)
    (s : ℝ) (owner : K → J) (Q : K → ℝ → Read Z.series (fun _ => t.env)) (δ : K → ℝ)

open Erdos366.MixedGate Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

theorem priced1714 (ε : ℝ) (hn : ∀ j, normalizer (r j) = normalizer t) :
    let Y := (middle1638 t pr l s).read Z
    (∀ j, ((middle1638 (r j) pr l s).read Z).cost +
      ((Y ⊔ (Finset.univ.filter (fun i => owner i = j)).sup (fun i => Q i (δ i))).cost - Y.cost) ≤
      (1/2 : ℝ) • (((base (r j) pr l + extension (r j) (M j) h).read Z).cost +
        ((base (r j) pr l + extension (r j) (R j) k).read Z).cost) + Asymptotic.const Z.U ε) →
    (∀ i, Q i 0 ≤ Y) →
    (∀ i, ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      Segment Z θ (Q i (a * δ i)) (Q i (b * δ i))
        (Q i (Erdos366.Raise.mix θ (a * δ i) (b * δ i)))) →
    let W := Finset.univ.sup (fun i => Q i (δ i / (Fintype.card J:ℝ)))
    ∀ (P : Read Z.series (fun _ => t.env)) {c a : Family t.Ω} {e : ℝ},
      P.Realizes (fun i => a (Z.series.lab i)) →
      (t.background.read Z).Realizes (fun i => c (Z.series.lab i)) →
      Covers Z t.env c a e →
      ∀ (b V η : ℝ) (Δ : J → ℝ), 0 ≤ s → 0 ≤ b →
      ∀ (o : cells229 t D ≃ Fin (Fintype.card (cells229 t D))) (u : cells229 t D → ℝ),
      Antitone (fun i => t.floor (o.symm i).1.1 + (s+b)) →
      (∀ i : cells229 t D, ∀ U : Read Z.series (fun _ => t.env),
        P ≤ U → W ≤ U → t.markers.read Z ≤ U → (prefixes t pr l).read Z ≤ U →
        (row229 t (ident1615 E D) i).read Z (t.floor i.1.1 + s) ≤ U →
        (∀ j, o j < o i → (row229 t (ident1615 E D) j).read Z (t.floor i.1.1 + (s+b)) ≤ U) →
        (U ⊔ (row229 t (ident1615 E D) i).read Z (t.floor i.1.1 + (s+b))).cost - U.cost ≤
          Asymptotic.const Z.U (u i)) →
      ((∑ i, u i)+(e+e)+ε) / normalizer t ≤ V - ((∑ j, Δ j)/(Fintype.card J:ℝ) - η)/2 →
    (∑ j, Δ j) - (Fintype.card J:ℝ)*η ≤ ∑ j, (charge1646 Z.testPrice (r j) pr l (M j) h +
        charge1646 Z.testPrice (r j) pr l (R j) k -
        2 * charge1646 Z.testPrice (r j) pr l (ident1615 E C) (fun _ => s) - 2 * (charge1646 Z.testPrice (shiftObs187 t s) pr l (ident1615 E D) (fun _ => b) - V)) := by
  intro Y ends zero seg W P c a e hp hc cover b V η Δ hs hb o u anti step cost
  have bound := gain1658 t pr l Z P W hp hc cover s b hs hb o u anti step
  exact charged1713 r t pr l Z M h R k s owner Q δ ε hn ends zero seg
    (charge1646 Z.testPrice (shiftObs187 t s) pr l (ident1615 E D) (fun _ => b))
    V _ η Δ bound cost

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priced1714
