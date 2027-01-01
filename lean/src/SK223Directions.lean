import SK221Frames
import SK221Weight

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


/-- The marked conjugates and precisely the flag directions with
nonzero weight. Zero-weight flags need not form a finite family. -/
def dirs223 (x y : E) (T : Family E) : Set (E × E) :=
  Set.range (fun g : Gal(E/ℚ) => (g x, g y)) ∪
    {z | ∃ (p : Nat.Primes) (v : PPlace E p.val), (T p v).w ≠ 0 ∧
      (((T p v).f.i : E), ((T p v).f.j : E)) = z}

omit [IsGalois ℚ E] in
theorem memMark223 (x y : E) (T : Family E) (g : Gal(E/ℚ)) :
    (g x,g y) ∈ dirs223 x y T :=
  Or.inl ⟨g,rfl⟩

omit [IsGalois ℚ E] in
theorem memFlag223 (x y : E) (T : Family E) (p : Nat.Primes) (v : PPlace E p.val)
    (hw : (T p v).w ≠ 0) :
    (((T p v).f.i : E), ((T p v).f.j : E)) ∈ dirs223 x y T :=
  Or.inr ⟨p,v,hw,rfl⟩

omit [IsGalois ℚ E] in
theorem dirsFinite223 {T : Family E} (hT : Wdata x y T) : (dirs223 x y T).Finite := by
  obtain ⟨S,hS⟩ := hT.2
  let f : (Σ p : ↥S, PPlace E p.val.val) → E × E :=
    fun ⟨p,v⟩ => (((T p.val v).f.i : E), ((T p.val v).f.j : E))
  refine (Set.finite_range (fun g : Gal(E/ℚ) => (g x,g y))).union
    ((Set.finite_range f).subset ?_)
  rintro z ⟨p,v,hv,rfl⟩
  have hp : p ∈ S := by by_contra h; exact hv (hS p h v)
  exact ⟨⟨⟨p,hp⟩,v⟩,rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.dirs223
#print axioms Erdos366.Skeleton.Neutral.memMark223
#print axioms Erdos366.Skeleton.Neutral.memFlag223
#print axioms Erdos366.Skeleton.Neutral.dirsFinite223
