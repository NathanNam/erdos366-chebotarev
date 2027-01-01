import AA19Cover

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}

variable [Fintype β] [Fintype γ] (A : Family p β) (pad : Bool)

def fiber (A : Family p β) (pad : Bool) (γ : Type) [Fintype γ] (j : β) : Finset (Visit A pad γ) :=
  Finset.univ.filter fun z => label z = j

theorem incidence (j : β) (z : Visit A pad γ) :
    z ∈ fiber A pad γ j ↔ z.1 ∈ (Finset.univ : Finset (Cell A pad γ)) ∧ label z = j := by
  simp [fiber]

theorem inhabited_fiber [Nonempty γ] (j : β) :
    (fiber A true γ j).Nonempty := by
  obtain ⟨y⟩ := ‹Nonempty γ›
  let i : Cell A true γ := ⟨({0} : Set ℤ) ×ˢ univ,y,Or.inr ⟨rfl,rfl⟩⟩
  let z : Visit A true γ := ⟨i,⟨(0,j),rfl,mem_univ _⟩⟩
  exact ⟨z,(incidence A true j z).mpr ⟨Finset.mem_univ _,rfl⟩⟩

theorem fiber_union (c : ℝ → γ) (j : β) :
    (⋃ z ∈ fiber A pad γ j, original c z) = A.active j := by
  rw [← original_cover c A pad j]
  simp only [incidence,Finset.mem_univ,true_and]

theorem fiber_disjoint (c : ℝ → γ) (j : β) :
    Set.PairwiseDisjoint (fiber A pad γ j : Set (Visit A pad γ)) (original c) := by
  intro z hz y hy hne
  have he := ((incidence A pad j z).mp hz).2.trans ((incidence A pad j y).mp hy).2.symm
  exact Set.disjoint_left.mpr fun _ hs ht => hne (occurrence_unique c he hs ht)

end
end Erdos366.Cells
