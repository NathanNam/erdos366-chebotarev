import SK1563End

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
   {B : Type} {j N r s : ℕ} {h : B → ℝ} (z : tuples1561 v j → 𝓞 E)
   (g : Gal(E/ℚ)) (F : Finset B) (D : B → Band) (o : B → ℕ)

def area1668 (h : B → ℝ) (n₀ : ℕ) :=
  ∑ k ∈ range n₀, ∫ t, Erdos366.Sep.high (F.filter fun i => k < o i)
    (fun i => (D i).up 0 (h i)) t ∂logHaar

def list1668 (r s : ℕ) (h : B → ℝ) (a : ℝ) :
    Read Z.series (fun _ => Env.atom I (tuples1561 v j)) :=
  F.sup fun i =>
    (arithmetic Z I (incl v) g a (o i) r s ((D i).up 0 (h i))).read
      (fun _ y => modO (v.resPrime.val^r) (z y))

theorem tile1668 (sp : Split E v.resPrime.val)
    (hz : ∀ y, ∀ hj : j ≤ (Tile.place (branch1561 v g)).e * r,
      Tile.project (branch1561 v g) hj (modO (v.resPrime.val^r) (z y)) = y g)
    (hκ : 0 < κ) (hj : 1 ≤ j) (hn : 1 ≤ N) (hr : j+N-1 ≤ r) (hs : r < s)
    (hh : ∀ i ∈ F, 0 ≤ h i) (ho : ∀ i ∈ F, o i ≤ j)
    (hb : ∃ b : Set ℝ, IsBand b ∧ SimpleBand (v.resPrime.val:ℝ) b ∧ ∀ i ∈ F, (D i : Set ℝ) ⊆ b)
    (he : ∀ i ∈ F, (D i).hi * h i ≤ Erdos366.Rho.top v.resPrime N r s) :
    Erdos366.Product.Original Z I (tuples1561 v j) (Tile.Alphabet (branch1561 v g) j)
      (fun y => y g) (list1668 Z I z g F D o r s h) (area1668 F D o h j) := by
  obtain ⟨b,band,simple,sub⟩ := hb
  have resid : (Tile.place (branch1561 v g)).resPrime.val = v.resPrime.val :=
    congrArg Subtype.val (Tile.place_prime (branch1561 v g))
  have degree := (sp _ resid).2
  have hsimp : SimpleBand ((v.resPrime.val:ℝ)^(Tile.place (branch1561 v g)).f) b := by
    rw [degree,pow_one]
    exact simple
  have le := Tile.in_range (branch1561 v g) (show j ≤ r by omega)
  unfold area1668
  refine Erdos366.Product.Original.jet (incl v) g hκ hj hn hr hs le band hsimp
    (fun y => y g) (fun _ y => modO (v.resPrime.val^r) (z y))
    (fun _ y => hz y le) F o (fun i => (D i).up 0 (h i))
    ho ho (fun i _ => (D i).window_up 0 (h i)) ?_ ?_
  · intro i hi
    exact .of_forall fun t ht => (D i).up_of_notMem 0 (h i) (fun h => ht (sub i hi h))
  · intro i hi
    refine .of_forall fun t _ => ?_
    by_cases ht : t ∈ D i
    · rw [Band.up_of_mem _ _ _ ht,max_eq_right (hh i hi)]
      exact (mul_le_mul_of_nonneg_right (Band.mem_iff.mp ht).2.le (hh i hi)).trans (he i hi)
    · rw [Band.up_of_notMem _ _ _ ht,mul_zero]
      exact (mul_nonneg ((D i).pos.trans (D i).lt).le (hh i hi)).trans (he i hi)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.area1668
#print axioms Erdos366.Skeleton.Neutral.list1668
#print axioms Erdos366.Skeleton.Neutral.tile1668
