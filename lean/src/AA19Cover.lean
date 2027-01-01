import AA19Cell

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}

variable {A : Family p β} {pad : Bool} (c : ℝ → γ)

abbrev Visit (A : Family p β) (pad : Bool) (γ : Type) := Σ i : Cell A pad γ, ↥i.val

def label (z : Visit A pad γ) : β := z.2.val.2

def original (z : Visit A pad γ) : Set ℝ :=
  (fun u => (p.val:ℝ)^z.2.val.1 * u) '' piece c z.1

theorem cover (A : Family p β) (pad : Bool) :
    (⋃ i : Cell A pad γ, piece c i) = base p := by
  apply Set.Subset.antisymm (iUnion_subset fun _ _ h => h.1.1)
  exact fun u hu => mem_iUnion.mpr ⟨⟨pattern A u,c u,Or.inl ⟨u,hu,rfl⟩⟩,⟨hu,rfl⟩,rfl⟩

theorem original_sub (z : Visit A pad γ) : original c z ⊆ A.active (label z) := by
  rintro _ ⟨u,hu,rfl⟩
  have he : pattern A u = z.1.val := hu.1.2
  exact (show z.2.val ∈ pattern A u by rw [he]; exact z.2.property)

theorem occurrence_exists (pad : Bool) {j : β} {t : ℝ} (ht : t ∈ A.active j) :
    ∃ z : Visit A pad γ, label z = j ∧ t ∈ original c z := by
  obtain ⟨r,u,hu,h⟩ := coordinates p ((A.band j).pos ht)
  have hz : (r,j) ∈ pattern A u := show (p.val:ℝ)^r*u ∈ A.active j from h.symm ▸ ht
  let i : Cell A pad γ := ⟨pattern A u,c u,Or.inl ⟨u,hu,rfl⟩⟩
  exact ⟨⟨i,⟨(r,j),hz⟩⟩,rfl,u,⟨⟨hu,rfl⟩,rfl⟩,h⟩

theorem occurrence_unique {z y : Visit A pad γ} (hj : label z = label y)
    {t : ℝ} (hz : t ∈ original c z) (hy : t ∈ original c y) : z = y := by
  obtain ⟨i,x⟩ := z
  obtain ⟨j,w⟩ := y
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨v,hv,h⟩ := hy
  obtain ⟨hr,rfl⟩ := unique_coordinates hv.1.1 hu.1.1 h
  have he : i = j := cell_ext ((Eq.symm hu.1.2).trans hv.1.2) ((Eq.symm hu.2).trans hv.2)
  subst j
  have : x = w := Subtype.ext (Prod.ext hr.symm hj)
  rw [this]

theorem original_cover (A : Family p β) (pad : Bool) (j : β) :
    (⋃ z : Visit A pad γ, ⋃ (_ : label z = j), original c z) = A.active j := by
  apply Set.Subset.antisymm
  · exact iUnion₂_subset fun z hj => hj ▸ original_sub c z
  · intro t ht
    obtain ⟨z,hj,hz⟩ := occurrence_exists c pad ht
    exact mem_iUnion₂.mpr ⟨z,hj,hz⟩

end
end Erdos366.Cells
