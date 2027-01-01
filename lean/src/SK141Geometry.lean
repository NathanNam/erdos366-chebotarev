import SK141Model

/-! Leaf and output conditions for Spectral 8661–8733.
The batch average is on the packet factor of the product. -/
namespace Erdos366.Skeleton.Calibration
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open Erdos366.Skeleton.Depths
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 9200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable (p : Plan d G)

def logSize (J : Band) : ℝ := Real.log (J.hi / J.lo)

def currentBands : Prop :=
  ∀ (i : ↥d.positiveMass) (l : L) (g : Gal(E/ℚ)),
    (∀ u : ℝ, 0 < u → (d.marked i.val l g u ↔
      ∃ I : Band, (l,g,I) ∈ p.current i ∧ u ∈ I)) ∧
    ∀ I J : Band, (l,g,I) ∈ p.current i → (l,g,J) ∈ p.current i → I ≠ J →
      I.hi < J.lo ∨ J.hi < I.lo

def oldBands (C : ℝ) (k : ℕ) : Prop :=
  ((Finset.univ.biUnion p.old).card : ℝ) ≤ C * G ∧
  ∀ a, ∀ z ∈ p.old a,
    p.κ₀ * Real.exp G < share d z.1 * z.2.2.lo ∧
    1 / C ≤ logSize z.2.2 ∧ logSize z.2.2 ≤ C * (Real.log G)^k

/-- Distinguish assignments even at zero scale, including modular taps. -/
def separates : Prop :=
  ∀ (a : Fin p.A) (c : Alphabet d) (z w : (p.pkt a c).Ω),
    (∀ (t : WindowPrice.Tap E (p.pkt a c).env) (h : ℝ),
      (.tap t, h) ∈ tapped d p a c → ∃ u : 𝓞 E, t.x z - t.x w = (t.m : 𝓞 E) * u) →
    z = w

def heights (C : ℝ) : Prop :=
  ∀ (a : Fin p.A) (c : Alphabet d) (z : (p.pkt a c).Ω)
      (b : Fin (batch G)) (σ : E →ₐ[ℚ] ℂ),
    let h := Real.exp (C * (G:ℝ)^100)
    ‖σ ((p.pkt a c).value b z : E)‖ ≤ h ∧
    ∀ l, ‖σ ((p.pkt a c).leaf l b z : E)‖ ≤ h

def omega (a : Fin p.A) (i : Padded d) (l : L) : ℝ :=
  let ell := ∑ z ∈ p.old a, if z.1 = l then logSize z.2.2 else 0
  share d l * p.width a +
    (ell + Sum.elim (fun j : ↥d.positiveMass =>
     GainLink.Packet.B (SlotEnergy.indicator d.marked j.val l)) (fun _ => 0) i) / Module.finrank ℚ E

def squareMean (a : Fin p.A) (i : Padded d) (l : L) : ℝ :=
  let t := p.pkt a (Sum.inl i)
  (∑ z : t.Ω, ∑ b, ∑ σ : E →ₐ[ℚ] ℂ, ‖σ (t.leaf l b z : E)‖^2) /
    ((Fintype.card t.Ω : ℝ) * batch G * Module.finrank ℚ E)

def tiny (k G : ℕ) : ℝ := 1 / (G:ℝ)^k

def geometry (q : ∀ G : ℕ, Plan d G) : Prop :=
  (∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ᶠ G : ℕ in atTop,
    currentBands d (q G) ∧ oldBands d (q G) C k ∧ separates d (q G) ∧
    heights d (q G) C ∧ ∀ a, |(q G).floor a - (G:ℝ)^6| ≤ C * G) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop, ∀ a,
    |(q G).width a / (G:ℝ)^100 - 1| ≤ ε) ∧
  ∀ k : ℕ, ∀ᶠ G : ℕ in atTop, ∀ l : L,
    |((q G).tag l).mass / (q G).out.mass - 1| ≤ tiny k G ∧
    ∀ a i, squareMean d (q G) a i l ≤
      Real.exp (2 * (omega d (q G) a i l + GainLink.fieldDisc E / 2 -
        Real.log (2 * Real.pi * Real.exp 1) / 2 + tiny k G))

end
end Erdos366.Skeleton.Calibration
