import W19Source

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
    {r : Type} [Fintype r]

variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, CommRing (Y i)]
    (e : ∀ i, Y i →+ X i)
    (f : ∀ i, X i →+ X i) (g : ∀ i, Y i →+ Y i)

theorem square (P : BProbe L I X) (h : ∀ᶠ i in u, ∀ y, f i (e i y) = e i (g i y)) :
    (P.pull f).pull e = (P.pull e).pull g := by
  rw [BProbe.pull_pull,BProbe.pull_pull]
  exact BProbe.pull_congr _ h

/-- A correction commutes with change of input along a surjection
when the actions intertwine. Representatives need agree only eventually. -/
theorem correction_pull (P : BProbe L I X)
    (he : ∀ᶠ i in u, Function.Surjective (e i))
    (h : ∀ᶠ i in u, ∀ y, f i (e i y) = e i (g i y)) :
    (correction P f).pull e = correction (P.pull e) g := by
  apply BProbe.eq_of_cap_le
  · obtain ⟨hp,hk⟩ := (le_correction (correction P f) P f).mp le_rfl
    rw [le_correction,← square e f g _ h,le_bot_iff.mp hk,BProbe.pull_bot]
    exact ⟨BProbe.pull_mono e hp,le_rfl⟩
  · rw [cap_correction,← square e f g _ h,BProbe.cap_pull e _ he,
        BProbe.cap_pull e _ he,BProbe.cap_pull e _ he,cap_correction]

end
end Erdos366.Diagonal
