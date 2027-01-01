import A64Over

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 170000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone Erdos366.Columns
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R]
variable (φ : R →+* GermRing u.toFilter X)

variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, CommRing (Y i)]

theorem test_coords (P : BProbe L I X) (Q : BProbe L I Y)
    (z : ∀ i, Y i) (y : ∀ i, X i)
    (inc : ∀ i, X i → Y i) (proj : ∀ i, Y i → X i)
    (h : ∀ (Ω : World L) (x : Ω.Val Y), Ω.Has Q.raw x →
      Ω.Has P.raw (fun i ω => proj i (x i ω)))
    (he : ∀ i a, proj i (z i * inc i a) = y i * a)
    (ha : Q.pull (mult z) = ⊥) :
    P.pull (mult y) = ⊥ := by
  rw [← le_bot_iff]
  apply BProbe.le_iff.mpr
  intro Ω x hx
  refine BProbe.has_pull.mpr ⟨hx,?_⟩
  have ht : Ω.Has (Probe.tap 0 : Probe L I X) x := hx
  have hl := BProbe.tap_map ht inc
  have hh := (BProbe.has_pull.mp (hl.mono (BProbe.raw_mono ha.le))).2
  exact (h Ω _ hh).congr (Eventually.of_forall fun j => funext fun ω => he j (x j ω))

end
end Erdos366.Action
