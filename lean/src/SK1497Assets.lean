import SK1497Geometry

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


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (W : ℕ → ℝ) (q : ∀ G, Plan d G)


def pieces1497 : Prop :=
  packetShape1497 d q ∧
  (∀ m : ℕ, ∀ᶠ G : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ G^40 →
      ∀ a c, |pieceNet228 d (q G) sys pr l 0 a c| ≤ tiny m G) ∧
  (∀ k : ℕ, 0 < k → ∀ᶠ G : ℕ in atTop, ∃ w : Fin (q G).A → ℝ,
      let f := discrepancy230 d (q G) (C := Current d)
        (fun x => Sum.inr (Sum.inr x)) pr sys.C w
      ∀ i : ℕ, 1 ≤ i → i ≤ k → |f i| ≤ (G:ℝ)^39 ∧ |f (G^40+i)| ≤ (G:ℝ)^39) ∧
  ∀ᶠ G : ℕ in atTop, jetSupply d (first d (q G)) (q G).κ₀
    (own d (q G)) (currentOnly d (q G))

theorem assets1497 (hp : 0 < cap) (hs : splitSequence E pr p₀)
    (hw : Tendsto (fun G => W G / (G:ℝ)^100) atTop (𝓝 1))
    (ha : ∀ᶠ G in atTop, ∃ (t : List (Move1493 d G cap))
      (u : Array1497 d p₀ t (W G)), q G = u.p)
    (hq : pieces1497 d sys pr q) :
    common d sys pr q := by
  obtain ⟨hpq,hz,hb,hj⟩ := hq
  have hg := shape1497 d p₀ pr cap W q hp hs hw ha hpq
  exact ⟨hg,reserve231 d sys pr q hg hz hb,hj⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pieces1497
#print axioms Erdos366.Skeleton.Neutral.assets1497
