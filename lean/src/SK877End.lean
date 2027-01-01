import SK630End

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


open Finset WindowPrice
open scoped BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 28000
variable (p : Plan d G) (i : ↥d.positiveMass) (l : L)
local notation "U₀" => fiber596 d p i l

omit [IsGalois ℚ E] in
def gal877 (z : ↥U₀) := z.val.2.1

omit [IsGalois ℚ E] in
def interval877 (z : ↥U₀) := expanded d l z.val.2.2 p.κ₀ p.pos G

omit [IsGalois ℚ E] in
theorem part877 (a : Fin p.A) (T : ℝ) :
    part596 d p a i l T =
      ∑ z : Fin (batch G) × ↥U₀, Test.win
        (win592 d p l (gal877 d p i l z.2,a,i,z.1)) (interval877 d p i l z.2) T := by
  let c : Current d := .inl (.inl i)
  change project d p (onX d) a c
      (windows d p a (onX d c) T p.κ₀ p.pos U₀) = _
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  simp only [windows,map_sum]
  rw [← Finset.sum_coe_sort U₀]
  refine sum_congr rfl fun z _ => sum_congr rfl fun b _ => ?_
  have h : z.val.1 = l := (mem_filter.mp z.property).2
  erw [project,Test.win,Test.pull_run,Cmd.pull]
  simp only [h]
  rfl

omit [IsGalois ℚ E] in
theorem separate877 (hs : currentSeparated d p) (j k : ↥U₀)
    (hne : j ≠ k) (hg : gal877 d p i l j = gal877 d p i l k) :
    (interval877 d p i l j).hi ≤ (interval877 d p i l k).lo ∨
    (interval877 d p i l k).hi ≤ (interval877 d p i l j).lo := by
  rcases j with ⟨⟨l',g,J⟩,hj⟩
  rcases k with ⟨⟨l'',g',K⟩,hk⟩
  obtain ⟨hj,h₁⟩ := mem_filter.mp hj
  obtain ⟨hk,h₂⟩ := mem_filter.mp hk
  change l' = l at h₁
  change l'' = l at h₂
  change g = g' at hg
  subst l' l'' g'
  exact hs i l g J K hj hk (by intro e;subst K;exact hne rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gal877
#print axioms Erdos366.Skeleton.Neutral.interval877
#print axioms Erdos366.Skeleton.Neutral.part877
#print axioms Erdos366.Skeleton.Neutral.separate877
