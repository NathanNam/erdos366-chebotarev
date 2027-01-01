import SK221Frames
import SK200Mesh
import SK199ArchDelta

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


open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.RealLocal

variable (D : Mesh)

omit [IsGalois ℚ E] in
/-- The increment from column zero to column one recovers the mark order. -/
theorem consecutive221 (hn : 0 < n) (u : ℝ) :
    orders d none 1 u (⟨1,Nat.succ_lt_succ hn⟩ : Fin (n+1)) =
      orders d none 1 u (0 : Fin (n+1)) + markOrder E 1 u := by
  simp only [orderSplit199, Fin.val_zero, Nat.mul_zero, Nat.add_zero, Nat.mul_one]

omit [IsGalois ℚ E] in
/-- A refinement of the symmetric orders refines the mark on open cells.
The values at the finitely many endpoints are irrelevant. -/
theorem mesh221 (hn : 0 < n) (_he : Even n) (hD : partition d D) :
    (∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
      (1 / D.z m - 1 / D.z (m+1))) = 4/3 := by
  let i : Fin (n+1) := ⟨1,Nat.succ_lt_succ hn⟩
  have hcell (m : ℕ) (hm : m < D.N) (u : ℝ) (hu : u ∈ Set.Ioo (D.z m) (D.z (m+1))) :
      orderProfile u = orderProfile ((D.z m + D.z (m+1))/2) := by
    let w := (D.z m + D.z (m+1))/2
    have ho := hD.2.2 1 m hm u hu w (bandMid183 D hm) none
    have hh : orders d none 1 u i = orders d none 1 w i := (ho i).1
    rw [show i = (⟨1,Nat.succ_lt_succ hn⟩ : Fin (n+1)) from rfl,
      consecutive221 d hn u, consecutive221 d hn w, (ho (0 : Fin (n+1))).1] at hh
    exact congrArg Nat.cast (Nat.add_left_cancel hh)
  have hoff (u : ℝ) (hu : 0 < u) (ho : u < D.z 0 ∨ D.z D.N < u) : orderProfile u = 0 := by
    have hh := consecutive221 d hn u
    rw [hD.2.1 1 none (⟨1,Nat.succ_lt_succ hn⟩ : Fin (n+1)) u hu ho, hD.2.1 1 none (0 : Fin (n+1)) u hu ho, zero_add] at hh
    change (markOrder E 1 u : ℝ) = 0
    rw [← hh, Nat.cast_zero]
  exact (openMesh200 D orderProfile hcell hoff).symm.trans order_linear_integral

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.consecutive221
#print axioms Erdos366.Skeleton.Neutral.mesh221
