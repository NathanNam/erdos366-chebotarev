import SK450End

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


open Metric
variable {N : ℕ} {L r ε δ : ℝ}
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

abbrev body451 (L r : ℝ) :=
  (Fin 4 → ↥(closedBall (0:ℂ) L)) × ↥(closedBall (0:ℂ) r) × (Fin 4 → ↥(sphere (0:ℂ) 1))

abbrev box451 (L r : ℝ) (N : ℕ) :=
  (Fin 2 → ↥(closedBall (0:ℂ) L)) × (Fin N → body451 L r)

def entry451 (hr : r < 1) (j : Fin N) (w : box451 L r N) : Row296 where
  x := (w.2 j).1 0
  y := (w.2 j).1 1
  a := (w.2 j).1 2
  b := (w.2 j).1 3
  c := (w.2 j).2.1
  z := (w.2 j).2.2 0
  t := (w.2 j).2.2 1
  α := (w.2 j).2.2 2
  β := (w.2 j).2.2 3
  hc := lt_of_le_of_lt (mem_closedBall_zero_iff.mp (w.2 j).2.1.property) hr
  hz := mem_sphere_zero_iff_norm.mp ((w.2 j).2.2 0).property
  ht := mem_sphere_zero_iff_norm.mp ((w.2 j).2.2 1).property
  hα := mem_sphere_zero_iff_norm.mp ((w.2 j).2.2 2).property
  hβ := mem_sphere_zero_iff_norm.mp ((w.2 j).2.2 3).property

theorem cont451 (hr : r < 1) (j : Fin N) : row340 (entry451 (L:=L) hr j) := by
  unfold row340 entry451
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> fun_prop

def fill451 (d : Row296) (h : ‖d.x‖ ≤ L ∧ ‖d.y‖ ≤ L ∧ ‖d.a‖ ≤ L ∧ ‖d.b‖ ≤ L ∧ ‖d.c‖ ≤ r) :
    body451 L r :=
  ⟨![⟨d.x,mem_closedBall_zero_iff.mpr h.1⟩,⟨d.y,mem_closedBall_zero_iff.mpr h.2.1⟩,
    ⟨d.a,mem_closedBall_zero_iff.mpr h.2.2.1⟩,⟨d.b,mem_closedBall_zero_iff.mpr h.2.2.2.1⟩],
   ⟨d.c,mem_closedBall_zero_iff.mpr h.2.2.2.2⟩,
   ![⟨d.z,mem_sphere_zero_iff_norm.mpr d.hz⟩,⟨d.t,mem_sphere_zero_iff_norm.mpr d.ht⟩,
     ⟨d.α,mem_sphere_zero_iff_norm.mpr d.hα⟩,⟨d.β,mem_sphere_zero_iff_norm.mpr d.hβ⟩]⟩

theorem bounded451 (N : ℕ) (L : ℝ) (hr₀ : 0 ≤ r) (hr : r < 1)
    (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ n₀ : ℕ, ∀ᶠ M : ℝ in atTop, ∀ n ≥ n₀, ∀ D : ℂ, ‖D‖ ≤ Real.exp (-M) →
      ∀ ω : ℂ, IsPrimitiveRoot ω (2*(m+1)) → ∀ u v : ℂ, ‖u‖ ≤ L → ‖v‖ ≤ L →
      ∀ d : Fin N → Row296,
      (∀ j, ‖(d j).x‖ ≤ L ∧ ‖(d j).y‖ ≤ L ∧ ‖(d j).a‖ ≤ L ∧ ‖(d j).b‖ ≤ L ∧ ‖(d j).c‖ ≤ r) →
      good450 m n D ω ε δ u v (List.ofFn d) := by
  let : CompactSpace ↥(closedBall (0:ℂ) L) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace ↥(closedBall (0:ℂ) r) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace ↥(sphere (0:ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  filter_upwards [uniform450 (T:=box451 L r N) N hr₀ hr he hd] with m hm
  let ds := List.ofFn (entry451 (N:=N) (L:=L) hr)
  obtain ⟨n₀,hM⟩ := hm Set.univ isCompact_univ (fun w => (w.1 0).val)
    (fun w => (w.1 1).val) (by fun_prop) (by fun_prop) ds (by simp [ds])
    (List.forall_mem_ofFn_iff.mpr (cont451 hr))
    (fun w _ => List.forall_mem_ofFn_iff.mpr fun j => mem_closedBall_zero_iff.mp (w.2 j).2.1.property)
  refine ⟨n₀,?_⟩
  filter_upwards [hM] with M hh
  intro n hn D hD ω hw u v hu hv d h
  let w : box451 L r N :=
    ⟨![⟨u,mem_closedBall_zero_iff.mpr hu⟩,⟨v,mem_closedBall_zero_iff.mpr hv⟩],
      fun j => fill451 (d j) (h j)⟩
  have g := hh n hn D hD ω hw w (Set.mem_univ _)
  rw [show ds.map (fun f => f w) = List.ofFn d by
    unfold ds
    rw [List.map_ofFn]
    rfl] at g
  exact g


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.body451
#print axioms Erdos366.Skeleton.Neutral.box451
#print axioms Erdos366.Skeleton.Neutral.entry451
#print axioms Erdos366.Skeleton.Neutral.cont451
#print axioms Erdos366.Skeleton.Neutral.fill451
#print axioms Erdos366.Skeleton.Neutral.bounded451
