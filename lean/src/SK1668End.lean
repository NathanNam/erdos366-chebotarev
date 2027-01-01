import SK1668Tile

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


open MeasureTheory Finset OAI.NumberTheory.Beal.Profile 
open Erdos366.BatchGate Erdos366.Action Erdos366.Rho Erdos366.SplitDigits
open Erdos366.Columns Erdos366
set_option maxRecDepth 17500
set_option maxHeartbeats 6200000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
   {B : Type} {j N r s : ℕ} {h : Gal(E/ℚ) → B → ℝ} (z : tuples1561 v j → 𝓞 E)
   (F : Gal(E/ℚ) → Finset B) (D : Gal(E/ℚ) → B → Band) (o : Gal(E/ℚ) → B → ℕ)

def bundle1668 (r s : ℕ) (h : Gal(E/ℚ) → B → ℝ) (a : ℝ) : Read Z.series (fun _ => Env.atom I (tuples1561 v j)) :=
  univ.sup fun g => list1668 Z I z g (F g) (D g) (o g) r s (h g) a

theorem exact1668 (sp : Split E v.resPrime.val)
    (hz : ∀ y g, ∀ hj : j ≤ (Tile.place (branch1561 v g)).e * r,
      Tile.project (branch1561 v g) hj (modO (v.resPrime.val^r) (z y)) = y g)
    (hκ : 0 < κ) (hj : 1 ≤ j) (hn : 1 ≤ N) (hr : j+N-1 ≤ r) (hs : r < s)
    {a : ℝ} (ha : 0 ≤ a) (hh : ∀ g, ∀ i ∈ F g, 0 ≤ h g i) (ho : ∀ g, ∀ i ∈ F g, o g i ≤ j)
    (hb : ∀ g, ∃ b : Set ℝ, IsBand b ∧ SimpleBand (v.resPrime.val:ℝ) b ∧
      ∀ i ∈ F g, (D g i : Set ℝ) ⊆ b)
    (he : ∀ g, ∀ i ∈ F g, (D g i).hi * h g i ≤ Erdos366.Rho.top v.resPrime N r s) :
    let T := (Read.tap (up a) (fun _ => id) :
      Read Z.series (fun _ => Env.atom I (tuples1561 v j)))
    (T ⊔ bundle1668 Z I z F D o r s h a).cost - T.cost =
      Asymptotic.const Z.U (I.mass * (∑ g, area1668 (F g) (D g) (o g) (h g) j)) := by
  have eq := Erdos366.Product.independent_tiles (a := a) (c := 0)
    (Y := fun g => Tile.Alphabet (branch1561 v g) j)
    (P := fun g => list1668 Z I z g (F g) (D g) (o g) r s (h g))
    (s := fun g => area1668 (F g) (D g) (o g) (h g) j) ha
    (fun g => tile1668 Z I z g (F g) (D g) (o g) sp (fun y => hz y g)
      hκ hj hn hr hs (hh g) (ho g) (hb g) (he g))
  simp only [sub_zero] at eq
  exact eq

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bundle1668
#print axioms Erdos366.Skeleton.Neutral.exact1668
