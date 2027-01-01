import SK158Layer
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- Number of levels contributed by one coordinate, including order zero. -/
theorem level_sum (M r : ℕ) (hr : r ≤ M) :
    (∑ a : Fin M, if a.val+1 ≤ r then 1 else 0) = r := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if a+1 ≤ r then (1:ℕ) else 0) M,
    ← Finset.sum_filter]
  have he : ((Finset.range M).filter fun a => a+1 ≤ r) = Finset.range r := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [he]
  simp

omit [IsGalois ℚ E] in
theorem liveInBlock (g : Gal(E/ℚ)) (u : ℝ) (k : ℕ) (h : Option S) :
    Fintype.card {i : Live d g u k // block i.val = h} =
      ∑ j, if k ≤ ShortRows.orders d h g u j then 1 else 0 := by
  rw [Fintype.card_subtype,Finset.card_filter]
  let active := fun i => k ≤ finalOrders d.scalar n g u i
  let : Fintype {i // active i} := inferInstanceAs (Fintype (Live d g u k))
  have ha := Finset.sum_subtype (Finset.univ.filter active)
    (p := active) (F := inferInstanceAs (Fintype (Live d g u k))) (by simp) (fun i => if block i = h then (1:ℕ) else 0)
  change (∑ i : {i // active i}, if block i.val = h then (1:ℕ) else 0) = _
  rw [← ha,Finset.sum_filter,Fintype.sum_sum_type]
  cases h with
  | none =>
    change _ = ∑ j : Fin (n+1), if k ≤ finalOrders d.scalar n g u (.inl j) then 1 else 0
    simp [block]
  | some s =>
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (n+1))))
      (by intro i _; simp [block]),zero_add,Finset.sum_eq_single s]
    · change _ = ∑ _j : Fin 1, if k ≤ finalOrders d.scalar n g u (.inr s) then 1 else 0
      simp [block]
    · intro j _ hj
      simp [block,hj]
    · simp

omit [IsGalois ℚ E] in
theorem liveSum (g : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) (h : Option S) :
    (∑ a : Fin (Fintype.card L), Fintype.card {i : Live d g u (a.val+1) // block i.val = h}) =
      ∑ j, ShortRows.orders d h g u j := by
  simp_rw [liveInBlock]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    level_sum _ _ (levelBound d g hu (ShortRows.column n h j))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.level_sum
#print axioms Erdos366.Skeleton.Neutral.liveInBlock
#print axioms Erdos366.Skeleton.Neutral.liveSum
