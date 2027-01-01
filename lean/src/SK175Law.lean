import SK174End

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

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open WindowPrice

variable (a : Plan d G)

/-- Specialize the grouped comparison to the actual marker test on X.
Extra windows use a common upper bound over embeddings. The cold
constant tops dominate both endpoints of the mode R shift. This
is an open proposition. The neutral substitution needs only its
instances on the selected bands and short rows. -/
def groupedAt175 (sys : WindowPrice.System E) : Prop :=
  let r := first d a
  ∀ B : Test E r.env, B.Taps →
  ∀ (J : Type) [Fintype J] (W : J → Win E r.env) (I : J → Band) (H V : J → ℝ),
    (∀ j, (W j).tau = 0) →
    (∀ (j : J) (φ : E →+* ℂ) (x : r.Ω),
      ‖φ (((W j).x x : E) / ((W j).d : E))‖ ≤ Real.exp (V j)) →
    let T := B + r.markers + ∑ j, Test.win (W j) (I j) (H j)
    let T' := B + r.markers + ∑ j, Test.win (W j) (I j)
      (H j + max (a.κ₀ * V j / (I j).lo) (a.κ₀ * V j / (I j).hi))
    ∀ F : Finset (FinPlace E), T.Covered F →
      ∑ v ∈ F, v.place.weight * (sys.C.cost T - (sys.W v a.κ₀).cost T) ≤
        sys.C.cost T' - sys.C.cost T +
        (normalizer r * archFee d a +
          ∑ j, a.κ₀ * (W j).cut.I.mass * Real.log 5 / (I j).lo)

omit [IsGalois ℚ E] in
theorem markerPure175 : (first d a).markers.Pure := by
  simp only [Calibration.first, restrictTo, project, windows, map_add, map_sum,
    Test.Pure, Test.all_sum, Test.all_add]
  intro i _ c _
  constructor <;> intro z _ k _ <;>
    erw [Test.win, Test.pull_run, Cmd.pull] <;>
    exact (Test.all_win _ _ _ _).mpr ⟨rfl,rfl⟩

omit [IsGalois ℚ E] in
/-- The installed product formula on the same assignment, with arbitrary
auxiliary windows and the library's independent marker prices. -/
theorem availablePF175 (sys : WindowPrice.System E) (B R : Test E (first d a).env)
    (hB : B.Taps) (F : Finset (FinPlace E))
    (hc : (B + (first d a).markers + R).Covered F) :
    let r := first d a
    let T := B + r.markers + R
    ∑ v ∈ F, v.place.weight * (sys.C.cost T - (sys.W v a.κ₀).cost T) ≤
      sys.C.cost (B + r.markers + R.discount a.κ₀) - sys.C.cost T +
        (a.κ₀ * r.markers.fee + a.κ₀ * R.fee) := by
  have h := sys.pf a.pos hc
  rw [map_add, map_add, hB.pure.discount, (markerPure175 d a).discount,
    map_add, map_add, hB.fee, zero_add, mul_add a.κ₀] at h
  exact h

/-- Even without auxiliary windows one needs a price estimate on the
same calibrated product. Record exactly what the proposed law implies. -/
theorem markerOnly175 (sys : WindowPrice.System E) (h : groupedAt175 d a sys)
    (B : Test E (first d a).env) (hB : B.Taps) (F : Finset (FinPlace E)) :
    let r := first d a
    let T := B + r.markers
    ∑ v ∈ F, v.place.weight * (sys.C.cost T - (sys.W v a.κ₀).cost T) ≤
      normalizer r * archFee d a := by
  have ht : (B + (first d a).markers).Pure :=
    (Test.all_add _ _ _).mpr ⟨hB.pure,markerPure175 d a⟩
  have h' := h B hB Empty (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) F
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, sub_self, zero_add] at h'
  exact h' (ht.covered F)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.groupedAt175
#print axioms Erdos366.Skeleton.Neutral.markerPure175
#print axioms Erdos366.Skeleton.Neutral.availablePF175
#print axioms Erdos366.Skeleton.Neutral.markerOnly175
