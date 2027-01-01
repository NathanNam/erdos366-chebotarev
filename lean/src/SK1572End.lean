import SK1557Data
import SK1559End
import SK1568End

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

theorem fromLetters1572 :
    ∀ᶠ G : ℕ in atTop, ∀ {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ),
    (G:ℝ)^6 ≤ Real.log v.resPrime.val →
    ∀ {cap W : ℝ} (t : List (Move1493Wide d G cap)) (q : Array1497Wide d p₀ t W)
      (i : Move1493Wide d G cap) (z : Fin q.p.A × Fin (Count d)) (b : Fin (batch G)),
    t.length = G-1 →
    (∀ x y, q.p.mix x y = ∏ c, grid1498Wide d t c (q.word x c) (q.word y c)) →
    ∀ (g : Gal(E/ℚ)) (c : slots1557 G → ℝ) (hc : ∀ k, 0 < c k)
      (H : ℝ) (N r s : ℕ),
    let M := matrix1557 d t i
    let j := row1557 d p₀ t q z
    ∀ l ∈ cells1568 d M j g,
    let A := depth1568 d M j g l
    let D := band1568 d c hc l
    0 < κ → 1 ≤ N → Fintype.card L+N-1 ≤ r → r < s → 0 ≤ H →
    D.hi * H ≤ Erdos366.Rho.top v.resPrime N r s →
    ∀ R : Read Z.series (fun _ => (XZ d q.p).env),
    (∀ f, rank1543 d p₀ t q f < rank1543 d p₀ t q z →
      Read.tap (up H) (fun _ => observed1554 d p₀ t q i f b) ≤ R) →
    (∀ x : Fin q.p.A × Alphabet d,
      active185 d g (middle1567 d l.2) A (col1557 d p₀ t q x l.1) →
      jet1559 (XZ d q.p) Z g A r s D H ((XZ d q.p).value x.1 b x.2) ≤ R) →
    jet1559 (XZ d q.p) Z g A r s D H (observed1554 d p₀ t q i z b) ≤ R := by
  filter_upwards [supplied1559 d p₀] with G step v κ Z hbig cap W t q i z b ht grid g c hc H
    N r s M j l hl A D hκ hn hr hs hH he R hx hy
  obtain ⟨bound,pivot⟩ := tall1568 d M j g hl
  let P := fun x => active185 d g (middle1567 d l.2) A (col1557 d p₀ t q x l.1)
  refine step Z hbig t q i z b grid g D.lo D.hi H (middle1567 d l.2) A N r s P hκ
    bound.1 hn ((Nat.sub_le_sub_right (Nat.add_le_add_right bound.2 N) 1).trans hr)
    hs D.pos hH he ?_ R hx hy
  rcases h : l.1 with k | e
  · right
    have he₀ : k.val < t.reverse.length := by rw [List.length_reverse,ht]; exact k.isLt
    let m := t.reverse[k.val]
    have hm : t.reverse[k.val]? = some m := List.getElem?_eq_getElem he₀
    refine ⟨k,m,hm,?_,?_⟩
    · have hk : M l.1 = m.M := by
        rw [h]
        change past1497 (reserveRows187 d) Move1493Wide.M t k.val = m.M
        simp [past1497,hm]
      have hj : j l.1 = (rank1543 d p₀ t q z).1 k := by rw [h]; rfl
      rw [hk,hj] at pivot
      exact pivot
    · intro x hmark
      unfold P
      rw [h]
      exact hmark
  · left
    refine ⟨?_,?_⟩
    · have hk : M l.1 = i.M := by rw [h]; rfl
      have hj : j l.1 = z.2 := by rw [h]; rfl
      rw [hk,hj] at pivot
      exact pivot
    · intro x hmark
      unfold P
      rw [h]
      exact hmark

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fromLetters1572
