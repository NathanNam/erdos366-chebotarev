import SK1714Hot
import SK1665End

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


open WindowPrice Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 1250000
set_option maxRecDepth 16500
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "F₀" => Alphabet d ⊕ Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀
local notation "J" => Fin (G^2)
local notation "N" => Count d
omit [IsGalois ℚ E]
open Erdos366.Raise
open Erdos366.MixedGate Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

theorem frame1714 (ε : ℝ) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (p : J → Plan D₀ G) (j₀ : J) (M : J → Rows d)
    (T : J → Matrix (Fin N ⊕ Y₀) F₀ (𝓞 E))
    (H : ℝ) (h : Fin N → ℝ) (q : J → Fin N → ℕ)
    (l : ℕ) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (hH : 0 ≤ H) :
    let r := fun j => restrictTo D₀ (p j) (spare1595 d Y₀)
    let t := restrictTo D₀ (p j₀) (reduced1633 d Y₀)
    let s := H/2
    let b := H/(2*(G:ℝ)^2)
    let V := b * shiftSlope187 t pr l (Fintype.card (Current d)) (reserveDepth d p₀ G)
    let Δ := fun j => delta1614 d (M j) (q j) H h
    let e₀ := index1604 d
    let M₁ := fun j => pad232 (Equiv.refl F₀) (M j)
    let R₁ := fun j => (T j).submatrix e₀.symm id
    let h₁ := Sum.elim h (fun _ : Y₀ => H)
    let k₁ := levels1606 d e₀ H h
    let Y := (middle1638 t pr l s).read Z
    (∀ j, restrictTo D₀ (p j) (reduced1633 d Y₀) = t) →
    ∀ {K : Type} [Fintype K] (owner : K → J)
      (Q : K → ℝ → Read Z.series (fun _ => t.env)) (δ : K → ℝ),
    (∀ j, ((middle1638 (r j) pr l s).read Z).cost +
      ((Y ⊔ (Finset.univ.filter (fun i => owner i = j)).sup (fun i => Q i (δ i))).cost - Y.cost) ≤
      (1/2 : ℝ) • (((base (r j) pr l + extension (r j) (M₁ j) h₁).read Z).cost +
        ((base (r j) pr l + extension (r j) (R₁ j) k₁).read Z).cost) + Asymptotic.const Z.U ε) →
    (∀ i, Q i 0 ≤ Y) →
    (∀ i, ∀ θ ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      Segment Z θ (Q i (a * δ i)) (Q i (b * δ i))
        (Q i (Erdos366.Raise.mix θ (a * δ i) (b * δ i)))) →
    let W := Finset.univ.sup (fun i => Q i (δ i / ((G:ℝ)^2)))
    ∀ (P : Read Z.series (fun _ => t.env)) {c a : Family t.Ω} {e : ℝ},
      P.Realizes (fun i => a (Z.series.lab i)) →
      (t.background.read Z).Realizes (fun i => c (Z.series.lab i)) →
      Covers Z t.env c a e →
      ∀ η : ℝ,
      ∀ (o : cells229 t U₀ ≃ Fin (Fintype.card (cells229 t U₀))) (u : cells229 t U₀ → ℝ),
      Antitone (fun i => t.floor (o.symm i).1.1 + (s+b)) →
      (∀ i : cells229 t U₀, ∀ U : Read Z.series (fun _ => t.env),
        P ≤ U → W ≤ U → t.markers.read Z ≤ U → (prefixes t pr l).read Z ≤ U →
        (row229 t (ident1615 E U₀) i).read Z (t.floor i.1.1 + s) ≤ U →
        (∀ j, o j < o i → (row229 t (ident1615 E U₀) j).read Z (t.floor i.1.1 + (s+b)) ≤ U) →
        (U ⊔ (row229 t (ident1615 E U₀) i).read Z (t.floor i.1.1 + (s+b))).cost - U.cost ≤
          Asymptotic.const Z.U (u i)) →
      ((∑ i, u i)+(e+e)+ε) / normalizer t ≤ V - ((∑ j, Δ j)/((G:ℝ)^2) - η)/2 →
    (∑ j, Δ j) - (G:ℝ)^2*η ≤ ∑ j, contrast1649 d p₀ pr p j₀ M T H h Z.testPrice l j := by
  intro r t s b V Δ e₀ M₁ R₁ h₁ k₁ Y he K inst owner Q δ ends zero seg W P c a e hp hc cover η o u anti step cost
  have : Nonempty J := ⟨j₀⟩
  have hn : ∀ j, normalizer (r j) = normalizer t := by
    intro j
    exact congrArg normalizer (he j)
  have ct : (Fintype.card J:ℝ) = (G:ℝ)^2 := by rw [Fintype.card_fin,Nat.cast_pow]
  have hs : 0 ≤ s := by unfold s; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  unfold W at step
  rw [← ct] at cost step
  rw [← ct]
  exact priced1714 r t pr l Z M₁ h₁ R₁ k₁ s owner Q δ ε hn ends zero seg
    P hp hc cover b V η Δ hs hb o u anti step cost

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.frame1714
