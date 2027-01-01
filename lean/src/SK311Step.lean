import SK307End
import SK221MarkMesh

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


open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open Global366.RealLocal
open scoped BigOperators

omit [IsGalois ℚ E] in
/-- The symmetric coordinate orders are step functions on the
original mesh, including the left endpoints of the cells. -/
theorem step311 (i : Fin (n+1)) :
    d.mesh.Step (fun g u => finalOrders d.scalar n g u (.inl i)) := by
  refine ⟨d.mesh.positive,d.mesh.increasing,?_,?_⟩
  · intro g m hm u hu
    exact congrFun (Component.orders_steps d.mesh d.rows d.step d.scalarStep g m hm u hu) (.inl i)
  · intro g u hu hout
    apply Nat.eq_zero_of_not_pos
    intro hpos
    let a := (d.rows.basis g u hu 1 one_pos).reindex ⟨.inl i,hpos⟩
    exact Nat.not_succ_le_zero _ (a.property.trans (le_of_eq ((d.step a.val).off_grid g u hu hout)))

omit [IsGalois ℚ E] in
theorem markStep311 (hn : 0 < n) : d.mesh.Step (markOrder E) := by
  let i : Fin (n+1) := ⟨1,Nat.succ_lt_succ hn⟩
  have h (u : ℝ) : finalOrders d.scalar n (1 : Aut E) u (.inl i) =
      finalOrders d.scalar n (1 : Aut E) u (.inl 0) + markOrder E 1 u :=
    consecutive221 d hn u
  refine ⟨d.mesh.positive,d.mesh.increasing,?_,?_⟩
  · intro g m hm u hu
    have hz := h u
    rw [(step311 d i).on_cell 1 m hm u hu,(step311 d 0).on_cell 1 m hm u hu,
      h (d.mesh.z m)] at hz
    exact (Nat.add_left_cancel hz).symm
  · intro g u hu hout
    have hz := h u
    rw [(step311 d i).off_grid 1 u hu hout,(step311 d 0).off_grid 1 u hu hout,
      zero_add] at hz
    exact hz.symm

def scalar311 (a : E) : Unit → Profile (Aut E) :=
  fun _ g u => if common307 a g⁻¹ then 0 else markOrder E 1 u

omit [IsGalois ℚ E] in
theorem allSteps311 (hn : 0 < n) (i : Coord n Unit) :
    d.mesh.Step (fun g u => finalOrders (scalar311 (x/y)) n g u i) := by
  cases i with
  | inl j => exact step311 d j
  | inr s =>
    change d.mesh.Step (scalar311 (x/y) s)
    refine ⟨d.mesh.positive,d.mesh.increasing,?_,?_⟩
    · intro g m hm t ht
      simp only [scalar311,(markStep311 d hn).on_cell 1 m hm t ht]
    · intro g t ht h
      simp only [scalar311,(markStep311 d hn).off_grid 1 t ht h,ite_self]

omit [IsGalois ℚ E] in
theorem size311 (hn : 0 < n) (a : E) (s : Unit) (g : Aut E) (u : ℝ) (_hu : 0 < u) :
    scalar311 a s g u ≤ 3*n := by
  have ha : orderAt (1/u) ≤ 2 := by unfold orderAt; split_ifs <;> decide
  unfold scalar311
  split
  · exact Nat.zero_le _
  change orderAt (1/u) ≤ 3*n
  omega


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.step311
#print axioms Erdos366.Skeleton.Neutral.markStep311
#print axioms Erdos366.Skeleton.Neutral.scalar311
#print axioms Erdos366.Skeleton.Neutral.allSteps311
#print axioms Erdos366.Skeleton.Neutral.size311
