import SK1577Sites
import SK1575History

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


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Real Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 14500
variable {k e : ℕ} (B : Board L E G k e) (t : Fin (lengthOf B) → ℝ)
  (picks : Picks G) {C : ℝ}
variable (hc : 1 ≤ C) (cap : Caps B C)

def extraAut1577 (a : extra1577 B) := (extraRaw1577 B a).2.aut

omit [IsGalois ℚ E] [Fintype L] in
include hc cap in
theorem strict1577 (a : extra1577 B) :
    (Erdos366.Phases.shift t (extraRaw1577 B a)).lo <
      (Erdos366.Phases.shift t (extraRaw1577 B a)).hi := by
  let signs : Signs G k := fun _ => 0
  let pick : Picks G := fun a => ⟨0,Nat.pow_pos (Nat.zero_lt_of_lt a.isLt)⟩
  have h := (oldFacts1511 B a.1 signs pick hc cap _ (List.mem_append.mpr (.inr (extraMem1577 B a)))).2.2.1
  let z := Erdos366.Phases.shift t (extraRaw1577 B a)
  have w : 0 < width z := by
    rw [show width z = _ from width_shift t _]
    exact (one_div_pos.mpr (zero_lt_one.trans_le hc)).trans_le h
  exact (one_lt_div z.pos).mp ((Real.log_pos_iff (div_pos (z.pos.trans_le z.order) z.pos).le).mp w)

def extraBand1577 (hc : 1 ≤ C) (cap : Caps B C) (a : extra1577 B) : Band :=
  let z := Erdos366.Phases.shift t (extraRaw1577 B a)
  ⟨z.lo,z.hi,z.pos,strict1577 B t hc cap a⟩

omit [IsGalois ℚ E] [Fintype L] in
theorem extraBox1577 (a : extra1577 B) (x : ℝ) (hx : x ∈ extraBand1577 B t hc cap a) :
    |log x - t (extraRaw1577 B a).1| ≤ (G:ℝ)/2 := by
  have hm := Band.mem_iff.mp hx
  exact in_slot (extraLocal1577 B hc cap a)
    (log_le_log (extraBand1577 B t hc cap a).pos hm.1)
    (log_le_log (Band.mem_pos _ hx) hm.2.le)

omit [IsGalois ℚ E] [Fintype L] in
theorem extraBill1577 :
    (∑ a, (extraBand1577 B t hc cap a).len) = fillers1575 B := by
  unfold fillers1575
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (∑ b, width (Erdos366.Phases.shift t (extraRaw1577 B (a,b)))) = _
  simp only [width_shift,extraRaw1577,commonFills1510,List.map_map]
  rw [← List.sum_ofFn]
  exact congrArg List.sum (by
    have h := congrArg (List.map (fun z => width (filler1510 B a z).2)) (List.ofFn_get (pool1510 B k))
    rw [List.map_ofFn] at h
    exact h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extraAut1577
#print axioms Erdos366.Skeleton.Neutral.strict1577
#print axioms Erdos366.Skeleton.Neutral.extraBand1577
#print axioms Erdos366.Skeleton.Neutral.extraBox1577
#print axioms Erdos366.Skeleton.Neutral.extraBill1577
