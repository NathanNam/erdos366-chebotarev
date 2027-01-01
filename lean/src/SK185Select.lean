import SK185Recover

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

variable (W : Matrix (Fin N) A (𝓞 E)) (U : Matrix (Fin N) B (𝓞 E)) (mark : A → Prop)
    (h : Fin N → ℝ)

omit [Fintype B] in
theorem select185 {X : ℝ} (hx : 2 ≤ X) (hN : (N:ℝ) ≤ X) (k : ℕ)
    (hW : ∀ i j, box185 (X^k) (W i j : E)) (hU : ∀ i j, box185 (X^k) (U i j : E))
    {p : ℕ} (hs : ∀ z : E, box185 (X^(2*degree185 k (Fintype.card (A ⊕ Fin N))+1)) z → safe p z)
    {w H : ℝ} (hw : w ≤ H) {i : Fin N} (hl : h i ≤ w)
    (v : Fin N → E) (hv : v ∈ forward (marked185 W mark) H h w)
    (hf : Erdos366.Skeleton.Depths.first v i) :
    ∃ y : Fin N → E, Erdos366.Skeleton.Depths.first y i ∧ y ∈ forward (marked185 W mark) H h w ∧
      (∀ j, box185 (X^(degree185 k (Fintype.card (A ⊕ Fin N)))) (y j)) ∧
      (h i < w → (∀ j, safe p (y j)) ∧ forwardUse p W U mark h w y) := by
  let l := degree185 k (Fintype.card (A ⊕ Fin N))
  have hone : 1 ≤ X^l := one_le_pow₀ (by linarith)
  have hzero : box185 (X^l) (0:E) := zero185 (zero_le_one.trans hone)
  have unit (x : E) (h : box185 (X^l) x) : safe p x :=
    hs x (grow185 hx (show l ≤ 2*l+1 by omega) h)
  rcases hl.eq_or_lt with h₀|hg
  · refine ⟨Erdos366.Skeleton.Depths.row E i,
      ⟨by simp [Erdos366.Skeleton.Depths.row],fun j hj => by
        simp [Erdos366.Skeleton.Depths.row,hj.ne']⟩,
      Submodule.subset_span (Or.inr ⟨i,rfl,h₀.ge⟩),fun j => ?_,
      fun h' => (h'.ne h₀).elim⟩
    unfold Erdos366.Skeleton.Depths.row
    split
    · exact one185 hone
    · exact hzero
  obtain ⟨z,hz,hbox,he,hi⟩ := recover185 W mark h hx hN k hW hw hg v hv hf
  let y := fun j => if j < i then (0:E) else z j
  let c := fun j => if j < i then -z j else (0:E)
  have eq (j) : y j = c j + z j := by
    by_cases hj : j < i <;> simp [c,y,hj]
  have hc (j) (hj : h j < w) : c j = 0 := by
    by_cases hi : j < i
    · simp [c,hi,he j ⟨hi,hj⟩]
    · simp [c,hi]
  have hy (j) : box185 (X^l) (y j) := by
    unfold y
    split
    · exact hzero
    · exact hbox j
  refine ⟨y,⟨by simpa only [y,lt_self_iff_false,ite_false] using hi,fun j hj => by simp [y,hj]⟩,
    ?_,hy,fun _ => ⟨fun j => unit _ (hy j),c,z,fun j => ⟨eq j,?_,unit _ (hbox j),hc j⟩,
      fun a => ⟨?_,markOnly185 W mark hz a⟩,fun b => ?_⟩⟩
  · rw [step179 _ _ _ hw]
    exact Submodule.mem_sup.mpr ⟨z,hz,c,(supported185 h w c).mpr hc,
      funext fun j => (add_comm (z j) (c j)).trans (eq j).symm⟩
  · apply unit
    unfold c
    split
    · exact neg185 (hbox j)
    · exact hzero
  · exact hs _ (kernelDot185 hx hN l hbox fun j => grow185 hx (degreeBase185 _ _) (hW j a))
  · exact hs _ (kernelDot185 hx hN l hbox fun j => grow185 hx (degreeBase185 _ _) (hU j b))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.select185
