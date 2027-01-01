import SK1559Cells
import SK1554End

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

theorem supplied1559 :
    ∀ᶠ G : ℕ in atTop, ∀ {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ),
    (G:ℝ)^6 ≤ Real.log v.resPrime.val →
    ∀ {cap W : ℝ} (t : List (Move1493Wide d G cap)) (q : Array1497Wide d p₀ t W)
      (i : Move1493Wide d G cap) (z : Fin q.p.A × Fin (Count d)) (b : Fin (batch G)),
    (∀ x y, q.p.mix x y = ∏ c, grid1498Wide d t c (q.word x c) (q.word y c)) →
    ∀ (g : Gal(E/ℚ)) (u w H l : ℝ) (a N r s : ℕ) (A : Fin q.p.A × Alphabet d → Prop),
    0 < κ → 1 ≤ a → 1 ≤ N → a+N-1 ≤ r → r < s → 0 < u → 0 ≤ H →
    w*H ≤ Erdos366.Rho.top v.resPrime N r s →
    ((z.2 ∈ pivots (jetSubspace d i.M 1 g l a) ∧
       ∀ x : Fin q.p.A × Alphabet d, active185 d g l a x.2 → A x) ∨
     (∃ (j : Fin (G-1)) (m : Move1493Wide d G cap), t.reverse[j.val]? = some m ∧
       (rank1543 d p₀ t q z).1 j ∈ pivots (jetSubspace d m.M 1 g l a) ∧
       ∀ x : Fin q.p.A × Alphabet d, active185 d g l a (q.word x.1 j) → A x)) →
    ∀ R : Read Z.series (fun _ => (XZ d q.p).env),
    (∀ f, rank1543 d p₀ t q f < rank1543 d p₀ t q z →
      Read.tap (up H) (fun _ => observed1554 d p₀ t q i f b) ≤ R) →
    (∀ x : Fin q.p.A × Alphabet d, A x →
      jet1559 (XZ d q.p) Z g a r s (Set.Ico u w) H ((XZ d q.p).value x.1 b x.2) ≤ R) →
    jet1559 (XZ d q.p) Z g a r s (Set.Ico u w) H (observed1554 d p₀ t q i z b) ≤ R := by
  filter_upwards [row1554 d p₀] with G step v κ Z hb cap W t q i z b hm g u w H l a N r s A
    hκ ha hn hr hs hu hH he hp R hx hy
  obtain ⟨D,k,f,m,c,_,unit,early,eq⟩ := step v.resPrime.val v.resPrime.property hb
    t q i z hm g l a A hp
  exact combine1559 (XZ d q.p) hκ ha hn hr hs hu hH he R D unit
    (observed1554 d p₀ t q i z b) m (fun j => observed1554 d p₀ t q i (f j) b)
    (univ.filter A) c (fun x => (XZ d q.p).value x.1 b x.2)
    (literal (XZ d q.p) z.1 b (i.M z.2)).typed
    (fun j => (literal (XZ d q.p) (f j).1 b (i.M (f j).2)).typed)
    (fun x => (XZ d q.p).typed x.1 b x.2)
    (fun j => hx (f j) (early j)) (fun x h => hy x (mem_filter.mp h).2) (eq b)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supplied1559
