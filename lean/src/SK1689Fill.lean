import SK1579End
import SK1679End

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


open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.UniformStep (width)
open Finset Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
omit [IsGalois ℚ E]
variable {k e : ℕ} (B : Board L E G k e) (u : Fin (lengthOf B) → ℝ)
    {C κ : ℝ} (hc : 1 ≤ C) (cb : Caps B C) (hκ : 0 < κ)

abbrev used1689 (G n : ℕ) := {i : Fin (G-1) // i.val < n}
abbrev filled1689 (m : ℕ) := {i : extra1577 B // i.1.val < m}

omit [Fintype L] in
theorem fill1689 (m : ℕ) :
    (∑ i : filled1689 B m, (auxiliary1579 B u hc cb hκ i.val).len) = fills1679 B m := by
  let f := fun i : extra1577 B => (auxiliary1579 B u hc cb hκ i).len
  have eq := Finset.sum_subtype (F:=inferInstanceAs (Fintype (filled1689 B m))) (p:=fun i : extra1577 B => i.1.val < m)
    (Finset.univ.filter fun i : extra1577 B => i.1.val < m) (fun i => by simp) f
  refine eq.symm.trans ?_
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  unfold fills1679
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a.val < m
  · simp only [f,ite_eq_left h,auxiliary1579,Band.len_scale]
    change (∑ b, width (Erdos366.Phases.shift u (extraRaw1577 B (a,b)))) = _
    simp only [width_shift,extraRaw1577,commonFills1510,List.map_map]
    rw [← List.sum_ofFn]
    exact congrArg List.sum (by
      have h' := congrArg (List.map (fun z => width (filler1510 B a z).2)) (List.ofFn_get (pool1510 B k))
      rw [List.map_ofFn] at h'
      exact h')
  · simp [h]

omit [Fintype L] in
theorem nonneg1689 (m : ℕ) : 0 ≤ fills1679 B m := by
  unfold fills1679
  refine Finset.sum_nonneg fun i _ => ?_
  split
  · refine List.sum_nonneg fun x hx => ?_
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact Real.log_nonneg ((one_le_div y.2.pos).mpr y.2.order)
  · exact le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.used1689
#print axioms Erdos366.Skeleton.Neutral.filled1689
#print axioms Erdos366.Skeleton.Neutral.fill1689
#print axioms Erdos366.Skeleton.Neutral.nonneg1689
