import SK171Mean
import SK160MeshR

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

open MeasureTheory
variable {β : Type} [Fintype β]

/-- Reported-frequency bands, before multiplication by the model scale. -/
def reportBands (p' : Nat.Primes) (B : β → Band) : Erdos366.Cells.Family p' β where
  active j := B j
  band j := OAI.NumberTheory.Beal.Profile.isBand_Ico (B j).pos _

theorem reportedMass (p' : Nat.Primes) (B : β → Band) :
    Erdos366.Scalar.frequencyMass (reportBands p' B) (fun _ => 1) =
      ∑ j, logSize (B j) := by
  rw [Erdos366.Scalar.masses]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [reportBands,Band.coe_eq, Nat.cast_one,one_mul, one_div,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (B j).lt.le,
    integral_inv_of_pos (B j).pos (B j).hi_pos]
  exact rfl

abbrev leafSites (A : Labels E L) (l : L) := ↥(A.filter (fun z => z.1 = l))

variable (A : Labels E L) (l : L)
def leafG (j : leafSites A l) : Gal(E/ℚ) := j.val.2.1

def leafB (j : leafSites A l) : Band :=
  j.val.2.2.scale (share d l) (by unfold share; positivity)

variable (i : ↥d.positiveMass)

omit [IsGalois ℚ E] in
theorem leafPieces (ha : currentBands d a) (w : FinPlace E) :
    Erdos366.Scalar.Pieces (v := w)
      (reportBands w.resPrime (leafB d (a.current i) l)) (leafG (a.current i) l) := by
  rintro ⟨⟨l₁,g,B⟩,hj⟩ ⟨⟨l₂,g',D⟩,hk⟩ hg t ht hu
  change g = g' at hg
  obtain ⟨hb,hl⟩ := Finset.mem_filter.mp hj
  obtain ⟨hd,hm⟩ := Finset.mem_filter.mp hk
  change l₁ = l at hl
  change l₂ = l at hm
  subst l₁ l₂ g'
  have hs : 0 < share d l := by unfold share; positivity
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact current_same d a ha i l g hb hd ((Band.mem_scale _ _ hs).mp ht)
    ((Band.mem_scale _ _ hs).mp hu)

omit [IsGalois ℚ E] in
theorem leafMarks (ha : currentBands d a) (p' : Nat.Primes)
    (σ : Gal(E/ℚ)) (t : ℝ) (ht : 0 < t) :
    d.marked i.val l σ t ↔ ∃ j : leafSites (a.current i) l,
      leafG (a.current i) l j = σ ∧ share d l * t ∈
        (reportBands p' (leafB d (a.current i) l)).active j := by
  rw [(ha i l σ).1 t ht]
  have hs : 0 < share d l := by unfold share; positivity
  constructor
  · rintro ⟨B,hB,htB⟩
    exact ⟨⟨(l,σ,B), Finset.mem_filter.mpr ⟨hB,rfl⟩⟩,rfl,
      (Band.mul_mem_scale B _ hs).mpr htB⟩
  · rintro ⟨⟨⟨l',g,B⟩,hj⟩,he,hm⟩
    change g = σ at he
    obtain ⟨hb,hl⟩ := Finset.mem_filter.mp hj
    change l' = l at hl
    subst l' g
    exact ⟨B,hb,(Band.mul_mem_scale B _ hs).mp hm⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reportBands
#print axioms Erdos366.Skeleton.Neutral.reportedMass
#print axioms Erdos366.Skeleton.Neutral.leafSites
#print axioms Erdos366.Skeleton.Neutral.leafG
#print axioms Erdos366.Skeleton.Neutral.leafB
#print axioms Erdos366.Skeleton.Neutral.leafPieces
#print axioms Erdos366.Skeleton.Neutral.leafMarks
