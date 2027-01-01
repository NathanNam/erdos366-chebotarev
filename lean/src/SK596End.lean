import SK286End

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


open WindowPrice Finset
open scoped BigOperators
set_option maxHeartbeats 5600000
set_option maxRecDepth 23000
variable (p : Plan d G)

def active596 (i : ↥d.positiveMass) := (p.current i).image Prod.fst
def fiber596 (i : ↥d.positiveMass) (l : L) :=
  (p.current i).filter (fun z => z.1 = l)

omit [IsGalois ℚ E] in
theorem support596 (i : ↥d.positiveMass) (l : L) :
    l ∈ active596 d p i ↔ (fiber596 d p i l).Nonempty := by
  simp only [active596,fiber596,mem_image,Finset.Nonempty,mem_filter]

omit [IsGalois ℚ E] in
theorem split596 {M : Type} [AddCommMonoid M] (i : ↥d.positiveMass)
    (f : L × Gal(E/ℚ) × Band → M) :
    ∑ z ∈ p.current i, f z =
      ∑ l : ↥(active596 d p i), ∑ z ∈ fiber596 d p i l.val, f z := by
  have h := Finset.sum_fiberwise_of_maps_to (s:=p.current i) (t:=active596 d p i)
    (g:=Prod.fst) (fun _ hz => mem_image_of_mem Prod.fst hz) f
  exact h.symm.trans (Finset.sum_coe_sort (active596 d p i)
    (fun l => ∑ z ∈ fiber596 d p i l, f z)).symm

omit [IsGalois ℚ E] in
def part596 (a : Fin p.A) (i : ↥d.positiveMass) (l : L) (T : ℝ) :
    Test E (Calibration.first d p).env :=
  project d p (onX d) a (.inl (.inl i))
    (windows d p a (.inl (.inl i)) T p.κ₀ p.pos (fiber596 d p i l))

omit [IsGalois ℚ E] in
theorem own596 (a : Fin p.A) (i : ↥d.positiveMass) (T : ℝ) :
    own d p a i T = ∑ l : ↥(active596 d p i), part596 d p a i l.val T := by
  let c : Current d := .inl (.inl i)
  have h : windows d p a (onX d c) T p.κ₀ p.pos (p.current i) =
      ∑ l : ↥(active596 d p i), windows d p a (onX d c) T p.κ₀ p.pos (fiber596 d p i l.val) := by
    simp only [windows]
    apply split596
  exact (congrArg (project d p (onX d) a c) h).trans (map_sum _ _ _)

theorem current596 (a : Fin p.A) (i : ↥d.positiveMass) :
    ∑ l, currentCharge d p a i l =
      ∑ l : ↥(active596 d p i), currentCharge d p a i l.val := by
  rw [Finset.sum_coe_sort]
  symm
  refine sum_subset (subset_univ _) fun l _ hn => ?_
  have h := mt (support596 d p i l).mpr hn
  unfold currentCharge
  exact ite_eq_right h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.active596
#print axioms Erdos366.Skeleton.Neutral.fiber596
#print axioms Erdos366.Skeleton.Neutral.support596
#print axioms Erdos366.Skeleton.Neutral.split596
#print axioms Erdos366.Skeleton.Neutral.part596
#print axioms Erdos366.Skeleton.Neutral.own596
#print axioms Erdos366.Skeleton.Neutral.current596
