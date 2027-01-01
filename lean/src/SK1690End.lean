import SK1690Column
import SK1690History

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
set_option maxHeartbeats 980000
set_option maxRecDepth 18000
variable (p₀ : ℕ → ℕ)

theorem supplied1690 :
    ∀ᶠ G : ℕ in atTop, ∀ {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ),
    (G:ℝ)^6 ≤ Real.log v.resPrime.val →
    ∀ {cap W : ℝ} (t : List (Move1493Wide d G cap)) (q : Array1497Wide d p₀ t W)
      {I : Type} [Fintype I] (ι : I → Alphabet d) (z : Fin q.p.A × I) (b : Fin (batch G)),
    (∀ x y, q.p.mix x y = ∏ i, grid1498Wide d t i (q.word x i) (q.word y i)) →
    ∀ (g : Gal(E/ℚ)) (u w H l : ℝ) (a N r s : ℕ),
    0 < κ → 1 ≤ a → 1 ≤ N → a+N-1 ≤ r → r < s → 0 < u → 0 ≤ H →
    w*H ≤ Erdos366.Rho.top v.resPrime N r s →
    let R₀ := restrictTo d q.p ι
    let X := fun α => signal R₀ α b (ident1615 E I z.2)
    ∀ R : Read Z.series (fun _ => R₀.env),
    (∀ α, key1656 d p₀ t q α < key1656 d p₀ t q z.1 →
      Read.tap (up H) (fun _ => X α) ≤ R) →
    ((∀ α, jet1559 R₀ Z g a r s (Set.Ico u w) H (R₀.value α b z.2) ≤ R) ∨
     (∃ (j : Fin (G-1)) (m : Move1493Wide d G cap), t.reverse[j.val]? = some m ∧
       key1656 d p₀ t q z.1 j ∈ pivots (jetSubspace d m.M 1 g l a) ∧
       ∀ α, active185 d g l a (q.word α j) →
         jet1559 R₀ Z g a r s (Set.Ico u w) H (R₀.value α b z.2) ≤ R)) →
    jet1559 R₀ Z g a r s (Set.Ico u w) H (X z.1) ≤ R := by
  filter_upwards [history1690 d p₀] with G step v κ Z hb cap W t q I _inst ι z b hm
    g u w H l a N r s hκ ha hn hr hs hu hH he R₀ X R hx hy
  rcases hy with full | ⟨j,m,hj,hp,active⟩
  · exact filler1690 R₀ b z.2 z.1 hκ ha hn hr hs hu hH he R full
  obtain ⟨D,k,f,c,_,unit,early,eq⟩ := step v.resPrime.val v.resPrime.property hb
    t q z.1 j m hj hm g l a hp
  exact combine1690 R₀ b z.2 z.1 hκ ha hn hr hs hu hH he R D unit f c
    (fun β => active185 d g l a (q.word β j)) eq (fun i => hx (f i) (early i)) active

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supplied1690
