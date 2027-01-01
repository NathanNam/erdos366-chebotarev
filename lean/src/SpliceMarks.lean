import SpliceEnd
import BlockPeak

/-! The physical Plan at a nonreal mark separates two genuine scalar
inputs. Neither witness can come from the original symmetric copy. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Interlace GainLink.Packet
set_option maxHeartbeats 5000000
variable {K : Type} [Field K] [NumberField K] {Z u x y c d : K} {n J : ℕ}
namespace Net

theorem companion (u : K) (hZ : Z^2+Z+1=0) :
    (1-u)*((1-Z)/3) - (Z-Z^2*u)*((1+2*Z)/3) = 1 := by
  linear_combination ((-2+u*(2*Z-1))/3)*hZ

variable {A : System K n}

theorem aux_witness (g g' : Aut K) (i : Coord n A.S)
    (hi : 2*n ≤ A.raw i g 2) (hj : A.raw i g' 2 < 2*n) :
    ∃ j : A.S, 2*n ≤ A.raw (.inr j) g 2 ∧ A.raw (.inr j) g' 2 < 2*n := by
  cases i with
  | inl l =>
    have hu : (0:ℝ) < 2 := by norm_num
    simp only [raw,dite_eq_left hu] at hi hj
    exact ((not_lt.mpr hi) hj).elim
  | inr j => exact ⟨j,hi,hj⟩

variable [IsGalois ℚ K]

theorem two_aux (hn : 0 < n) (φ : K →+* ℂ) (hnr : Profile366.notReal (φ Z) (φ u))
    (hd : (1-u)*d - (Z-Z^2*u)*c = 1) (h : works (1-u) (Z-Z^2*u) c d A) :
    ∃ i j : A.S, i ≠ j ∧
      2*n ≤ A.raw (.inr i) (SymBlock.base K) 2 ∧ A.raw (.inr i) (conjugator φ).symm 2 < 2*n ∧
      2*n ≤ A.raw (.inr j) (conjugator φ).symm 2 ∧ A.raw (.inr j) (SymBlock.base K) 2 < 2*n := by
  obtain ⟨⟨i,hi,hj⟩,⟨j,hr,hs⟩⟩ :=
    SymBlock.active_both (packetPlan hd h φ) hn φ (SymBlock.mark_differs φ hnr)
  rw [SymBlock.peak_eq] at hi hj hr hs
  obtain ⟨a,ha,hb⟩ := aux_witness _ _ i hi hj
  obtain ⟨b,hc,hd'⟩ := aux_witness _ _ j hr hs
  refine ⟨a,b,?_,ha,hb,hc,hd'⟩
  rintro rfl
  exact (not_lt.mpr ha) hd'

theorem at_mark (hn : 0 < n) (he : Even n) (hj : 0 < J) (order : Listing (Aut K))
    (φ : K →+* ℂ) (hZ : Z^2+Z+1=0) (hnr : Profile366.notReal (φ Z) (φ u)) :
    let A := construct (1-u) (Z-Z^2*u) ((1+2*Z)/3) ((1-Z)/3) n J order
    ∃ i j : A.S, i ≠ j ∧
      2*n ≤ A.raw (.inr i) (SymBlock.base K) 2 ∧ A.raw (.inr i) (conjugator φ).symm 2 < 2*n ∧
      2*n ≤ A.raw (.inr j) (conjugator φ).symm 2 ∧ A.raw (.inr j) (SymBlock.base K) 2 < 2*n :=
  two_aux hn φ hnr (companion u hZ) (constructed (companion u hZ) he hj order)

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.companion
#print axioms Net.two_aux
#print axioms Net.at_mark
