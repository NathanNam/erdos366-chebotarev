import SK1574Fill
import SK1572End
import SK1569End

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal Finset
set_option maxHeartbeats 5600000
set_option maxRecDepth 18000

variable (p₀ : ℕ → ℕ)

theorem readable1574 :
    ∀ᶠ G : ℕ in atTop, ∀ {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ),
    (G:ℝ)^6 ≤ Real.log v.resPrime.val →
    ∀ {cap W : ℝ} (t : List (Move1493Wide d G cap)) (q : Array1497Wide d p₀ t W)
      (i : Move1493Wide d G cap) (z : Fin q.p.A × Fin (Count d)) (b : Fin (batch G)),
    t.length = G-1 →
    (∀ x y, q.p.mix x y = ∏ c, grid1498Wide d t c (q.word x c) (q.word y c)) →
    ∀ (g : Gal(E/ℚ)) (c : slots1557 G → ℝ) (hc : ∀ k, 0 < c k)
      (H : ℝ) (N r s : ℕ),
    ∀ {Y : Type} [Fintype Y] (τ : Y → Gal(E/ℚ)) (U : Y → Band),
    let M := matrix1557 d t i
    let j := row1557 d p₀ t q z
    let A := tests1569 d M j τ
    let D := panel1569 d c hc U
    let o := height1569 (H:=Y) d M j
    0 < κ → 1 ≤ N → max 1 (Fintype.card L)+N-1 ≤ r → r < s → 0 ≤ H →
    (∀ a ∈ A g, (D a).hi * H ≤ Erdos366.Rho.top v.resPrime N r s) →
    ∀ R : Read Z.series (fun _ => (XZ d q.p).env),
    (∀ f, rank1543 d p₀ t q f < rank1543 d p₀ t q z →
      Read.tap (up H) (fun _ => observed1554 d p₀ t q i f b) ≤ R) →
    (∀ a ∈ A g, ∀ x : Fin q.p.A × Alphabet d,
      (match a with
      | .inl l => active185 d g (middle1567 d l.2) (o g a) (col1557 d p₀ t q x l.1)
      | .inr _ => True) →
      jet1559 (XZ d q.p) Z g (o g a) r s (D a) H ((XZ d q.p).value x.1 b x.2) ≤ R) →
    ∀ a ∈ A g, jet1559 (XZ d q.p) Z g (o g a) r s (D a) H
      (observed1554 d p₀ t q i z b) ≤ R := by
  filter_upwards [fromLetters1572 d p₀] with G step v κ Z hbig cap W t q i z b ht grid g c hc H N r s Y _inst τ U M j A D o hκ hn hr hs hH he R hx hy
  rintro (a|l) hi
  · exact step Z hbig t q i z b ht grid g c hc H N r s a (inl_mem_disjSum.mp hi) hκ hn
      ((Nat.sub_le_sub_right (Nat.add_le_add_right (le_max_right 1 (Fintype.card L)) N) 1).trans hr)
      hs hH (he _ hi) R hx (hy _ hi)
  · exact filler1574 d p₀ t q i z b Z g (U l) H N r s hκ hn (by omega) hs hH (he _ hi) R
      (fun x => hy _ hi x trivial)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.readable1574
