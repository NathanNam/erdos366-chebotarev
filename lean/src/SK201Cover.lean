import SK201Sheet
import SK177Limit
import SK175Law
import SK184PlainBase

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


open WindowPrice Erdos366.Skeleton.ShortRows
open OAI.NumberTheory.Beal.NeutralSubstitution
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  {m : ℕ} (R : Sheets201 E S n m) {δ : ℝ} (hδ : 0 < δ)
  (k : Option S × Gal(E/ℚ) → Fin m → ℕ)

def home201 : Finset (FinPlace E) := fibres177 E (b.pr ∪ large d a)

/-- Extra places occur only over a resonance in a chosen band.
Subtract the entire old set, including the large marker primes. -/
def extra201 (ρ : ℝ) : Finset (FinPlace E) :=
  fibres177 E (Finset.univ.biUnion fun z : Option S × Gal(E/ℚ) =>
    Finset.univ.biUnion fun i : Fin m => primes201 d b (ρ^(k z i)) ρ) \ home201 d b a

theorem disjoint201 (ρ : ℝ) :
    Disjoint (home201 d b a) (extra201 d b a k ρ) :=
  Finset.disjoint_sdiff

theorem cover201 (η : ℝ)
    (hR : ∀ h σ i, shortSheet201 d b h σ η (Real.exp δ) (k (h,σ) i) (R h σ i)) :
    (plain184 d b U a l + wins201 d t a R hδ k).Covered
      (home201 d b a ∪ extra201 d b a k (Real.exp δ)) := by
  rw [fixedMarkers184]
  refine (Test.all_add _ _ _).mpr ⟨Test.Pure.covered ((Test.all_add _ _ _).mpr
    ⟨(fixedTaps184 d b U a l).pure,markerPure175 d a⟩ : Test.Pure _) _,?_⟩
  simp only [wins201,Test.all_sum,Test.all_win]
  intro j _ v hv
  obtain ⟨α,r,σ,i,h,u⟩ := j
  refine (hR h σ i u).1 v (fun hp => hv ?_)
  by_cases ho : v ∈ home201 d b a
  · exact Finset.mem_union_left _ ho
  refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_,ho⟩)
  exact Finset.mem_biUnion.mpr ⟨v.resPrime,Finset.mem_biUnion.mpr
    ⟨(h,σ),Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩⟩,
    Finset.mem_image.mpr ⟨⟨v,rfl⟩,Finset.mem_univ _,rfl⟩⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.home201
#print axioms Erdos366.Skeleton.Neutral.extra201
#print axioms Erdos366.Skeleton.Neutral.disjoint201
#print axioms Erdos366.Skeleton.Neutral.cover201
