import LevelTest
import LevelClipCharge
import LevelPermStage

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

open Filter
open scoped Topology
variable {k m : ℕ} {H : ℝ} {x y : K} (T : Slots K M)

def fixedBatch (n j : ℕ) :=
  batch T (Clock.all K n j) (dyad_bounds (2*n)).2.1 j

theorem enough (n j k : ℕ) : 1 ≤ Fintype.card (Incoming (Supply T n j) (Move K n j) k) := by
  have c : Axis T := axis T 1
  exact Fintype.card_pos_iff.mpr ⟨.inl (.inl (c,⟨0,Nat.succ_pos _⟩),none)⟩

theorem fixed_levels (he : Even n) (hj : 0 < j) (hk : 0 < k) {X : ℝ} (hX : 192 ≤ X)
    (g : Aut K) (u : Freq) {b : ℕ} (hb : 0 < b) :
    (∑ p, reachedAt b (((fixedBatch T n j).sheet hk).sourceOrders X p g u.val)) =
    ∑ s, reachedAt b (finalOrders ((fixedBatch T n j).scalar k X) n g u.val s) :=
  packet_levels T (dyad_bounds (2*n)).2.1 g u b hb he hj hk hX

variable [IsGalois ℚ K]

/-- The two missing construction steps for this particular batch. -/
def Fits (x y : K) (H : ℝ) (m j k n : ℕ) : Prop :=
  (fixedBatch T n j).coreCost n ≤ (Module.finrank ℚ K:ℝ) * LevelClip.scheduleCharge n j ∧
  ∃ (Y : ℕ → ℝ) (hk : 0 < k) (hY : ∀ l, 192 ≤ Y l)
    (F : ∀ l, (fixedBatch T n j).Layout hk (Y l) x y n),
    Tendsto Y atTop atTop ∧
      ∀ N : ℕ, ∃ l ≥ N, Approximable ((fixedBatch T n j).sequence hk
        (dyad_bounds (2*n)).1 (enough T n j k) hY F l) H m

theorem stage (he : Even n) (hn : 0 < n) (hj : 0 < j)
    (hw : Fits T x y H m j k n) : Stage T x y (Dsource/6) H 5 4 m j k n := by
  obtain ⟨hc,Y,hk,hY,F,hy,ha⟩ := hw
  refine ⟨Supply T n j,Move K n j,inferInstance,inferInstance,dyad (2*n),fixedBatch T n j,
    Y,hk,(dyad_bounds (2*n)).1,enough T n j k,hY,F,?_,small T n hj,?_,hy,
    hc.trans (LevelClip.degree_scaled K he hn hj),ha⟩
  · exact (tree_linear hn (show 0 < 2 by decide) (le_refl (2*n))).1
  · exact legal T (Clock.all K n j) (dyad_bounds (2*n)).2.1 j

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms enough
#print axioms fixed_levels
#print axioms stage
