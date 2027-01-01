import SK1492Goals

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}

theorem directions1492 (T : Test1162 K) (Y : List (Exact1162 T)) :
    ∃ R : Set ℝ, R.Countable ∧ Dense R ∧ allowed1162 R T ∧
      ∀ t ∈ Y, directions1162 R t.c.I ∧ directions1162 R t.c.J := by
  let cuts := (T.taps.toFinset.image (fun t => t.c) ∪
    Y.toFinset.image (fun t => t.c)) ∪ univ.image (fun i => (T.w i).cut)
  let tags := (cuts.image (fun c => c.I) ∪ cuts.image (fun c => c.J)) ∪ univ.image T.rows.tag
  let ends := tags.image Sector.lo ∪ tags.image Sector.hi
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense ℝ
  let R := D ∪ (↑ends : Set ℝ)
  have he (s : Sector) (h : s ∈ tags) : directions1162 R s :=
    ⟨Or.inr (mem_union_left _ (mem_image_of_mem Sector.lo h)),
     Or.inr (mem_union_right _ (mem_image_of_mem Sector.hi h))⟩
  have hc (c : Cut) (h : c ∈ cuts) : directions1162 R c.I ∧ directions1162 R c.J :=
    ⟨he _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ h))),
     he _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h)))⟩
  refine ⟨R,hD.union ends.countable_toSet,hd.mono Set.subset_union_left,
    ⟨fun i => he _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))),?_,?_⟩,?_⟩
  · exact fun t ht => hc _ (mem_union_left _ (mem_union_left _
      (mem_image_of_mem _ (List.mem_toFinset.mpr ht))))
  · exact fun i => hc _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  · exact fun t ht => hc _ (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ (List.mem_toFinset.mpr ht))))

theorem reverseMean1492 (f : Factor → ℝ) (hf : Mean.Bdd f) (u : Factor) :
    reversed1492 (fun g => f (g*u)) = reversed1492 f := by
  have h (g : Factor) : rev1492 (g * rev1492 u) = rev1492 g * u := by
    apply Subtype.ext
    change (g.val * u.val⁻¹)⁻¹ = g.val⁻¹ * u.val
    rw [mul_inv_rev,inv_inv,mul_comm]
  simpa only [reversed1492,Mean.map_apply,Function.comp_def,h] using
    Erdos366.PacketCosts.invariant (rev1492 u) (f ∘ rev1492) (hf.comp _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.directions1492
#print axioms Erdos366.Skeleton.Neutral.reverseMean1492
