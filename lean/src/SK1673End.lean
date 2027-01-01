import SK1670End
import SK1672End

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
attribute [local instance] finite1672 nonempty1672
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
   {B : Type} {j N r s : ℕ} {h : Gal(E/ℚ) → B → ℝ} (Q : Finset ℕ) (z : codes1672 v j Q → 𝓞 E)
   (F : Gal(E/ℚ) → Finset B) (D : Gal(E/ℚ) → B → Band) (o : Gal(E/ℚ) → B → ℕ)

def bundle1673 (r s : ℕ) (h : Gal(E/ℚ) → B → ℝ) (a : ℝ) : Read Z.series (fun _ => Env.atom I (codes1672 v j Q)) :=
  univ.sup fun g => list1670 Z I z g (F g) (D g) (o g) r s (h g) a

def residues1673 (j : ℕ) (t : residueSlots1672 E Q → ℝ) :
    Read Z.series (fun _ => Env.atom I (codes1672 v j Q)) :=
  univ.sup fun x => Read.tap (up (t x)) (fun _ y => y (.inr x))

theorem exact1673 (sp : Split E v.resPrime.val)
    (hz : ∀ y g, ∀ hj : j ≤ (Tile.place (branch1561 v g)).e * r,
      Tile.project (branch1561 v g) hj (modO (v.resPrime.val^r) (z y)) = y (.inl g))
    (t : residueSlots1672 E Q → ℝ) (ht : ∀ x, 0 ≤ t x)
    (hκ : 0 < κ) (hj : 1 ≤ j) (hn : 1 ≤ N) (hr : j+N-1 ≤ r) (hs : r < s)
    {a : ℝ} (ha : 0 ≤ a) (hh : ∀ g, ∀ i ∈ F g, 0 ≤ h g i) (ho : ∀ g, ∀ i ∈ F g, o g i ≤ j)
    (hb : ∀ g, ∃ b : Set ℝ, IsBand b ∧ SimpleBand (v.resPrime.val:ℝ) b ∧
      ∀ i ∈ F g, (D g i : Set ℝ) ⊆ b)
    (he : ∀ g, ∀ i ∈ F g, (D g i).hi * h g i ≤ Erdos366.Rho.top v.resPrime N r s) :
    let T := (Read.tap (up a) (fun _ => id) :
      Read Z.series (fun _ => Env.atom I (codes1672 v j Q)))
    (T ⊔ (bundle1673 Z I Q z F D o r s h a ⊔ residues1673 Z I Q j (fun x => t x + a))).cost - T.cost =
      Asymptotic.const Z.U (I.mass * ((∑ g, area1668 (F g) (D g) (o g) (h g) j) +
        ∑ x : residueSlots1672 E Q, t x * Real.log (Nat.card (rf186 x.2.val)))) := by
  exact hybrid1670 Z I (alphabet1672 v j Q)
    (fun g => list1670 Z I z g (F g) (D g) (o g) r s (h g))
    (fun g => area1668 (F g) (D g) (o g) (h g) j) t ha
    (fun g => tile1670 Z I z g (F g) (D g) (o g) (fun y => y (.inl g)) sp
      (fun y => hz y g) hκ hj hn hr hs (hh g) (ho g) (hb g) (he g)) ht

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bundle1673
#print axioms Erdos366.Skeleton.Neutral.residues1673
#print axioms Erdos366.Skeleton.Neutral.exact1673
