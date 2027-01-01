import SK185Span
import SK185Marked
import SK185Solve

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

variable (W : Matrix (Fin N) A (𝓞 E)) (mark : A → Prop) (h : Fin N → ℝ)

theorem recover185 {X : ℝ} (hx : 2 ≤ X) (hN : (N:ℝ) ≤ X) (k : ℕ)
    (hW : ∀ i j, box185 (X^k) (W i j : E)) {w H : ℝ} (hw : w ≤ H)
    {i : Fin N} (hg : h i < w) (v : Fin N → E) (hv : v ∈ forward (marked185 W mark) H h w)
    (hf : Erdos366.Skeleton.Depths.first v i) :
    ∃ z ∈ marked185 W mark, (∀ j, box185 (X^(degree185 k (Fintype.card (A ⊕ Fin N)))) (z j)) ∧
        (∀ j, j < i ∧ h j < w → z j = 0) ∧ z i ≠ 0 := by
  obtain ⟨z,hz,hb,hi⟩ := extract185 h w _ hw hg v hv hf
  have hne : z ≠ 0 := fun h0 => hi (congrFun h0 i)
  have hn := used185 W mark hz hne
  obtain ⟨y,hy,ha,hb',hi'⟩ := solve185 hx hN k (fun a j => (W j a : E)) (fun a j => hW j a)
    (fun a => ¬possible185 W mark a) (fun j => j < i ∧ h j < w)
    (Erdos366.Skeleton.Depths.row E i) z (off185 W mark hz) hb (by rw [unitEval185]; exact hi)
  exact ⟨y,in185 W mark hn y ha,hy,hb',by rwa [unitEval185] at hi'⟩

omit [NumberField E] [Fintype A] in
theorem markOnly185 {z : Fin N → E} (hz : z ∈ marked185 W mark)
    (a : A) (ha : ¬mark a) : (∑ j, z j * (W j a : E)) = 0 :=
  off185 W mark hz a fun hm => ha hm.1

theorem neg185 {X : ℝ} {x : E} (h : box185 X x) : box185 X (-x) :=
  ⟨h.1.neg,fun σ => by rw [map_neg,norm_neg]; exact h.2 σ⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recover185
#print axioms Erdos366.Skeleton.Neutral.markOnly185
#print axioms Erdos366.Skeleton.Neutral.neg185
