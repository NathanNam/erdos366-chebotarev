import LevelEnd
import LevelScheduled

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

variable (T : Slots K M) (n j : ℕ)
def clusterOf (T : Slots K M) {n j : ℕ} : Supply T n j → Axis T :=
  Sum.elim Prod.fst (fun v => axis T v.1)

theorem delivered_off (i : Supply T n j) (g : Aut K) (u : ℝ)
    (h : axis T g ≠ clusterOf T i) :
    (fixedBatch T n j).delivered i g u = 0 := by
  cases i with
  | inl a =>
    change (place T (rep a.1)).core (initial K (dyad_bounds (2*n)).2.1).goal g u = 0
    apply core_off
    intro z hz
    exact h ((axis_on T a.1 g).mp ⟨z.1,hz.1⟩)
  | inr v =>
    change (place T v.1).core (offer (Clock.all K n j) (dyad_bounds (2*n)).2.1 v true).goal g u = 0
    apply core_off
    intro z hz
    exact h (Subtype.ext ((in_cluster T g v.1).mp ⟨z.1,hz.1⟩))

theorem displaced_off (v : Move K n j) (g : Aut K) (u : ℝ)
    (h : axis T g ≠ axis T v.1) :
    (fixedBatch T n j).displaced v g u = 0 := by
  apply core_off
  intro z hz
  exact h (Subtype.ext ((in_cluster T g v.1).mp ⟨z.1,hz.1⟩))

theorem active_cluster {b : ℕ} (hb : 0 < b) (g : Aut K) (u : ℝ) :
    (∀ i, b ≤ (fixedBatch T n j).delivered i g u → clusterOf T i = axis T g) ∧
    (∀ v, b ≤ (fixedBatch T n j).displaced v g u → axis T v.1 = axis T g) := by
  constructor
  · intro i hi
    by_contra h
    rw [delivered_off T n j i g u (Ne.symm h)] at hi
    exact hb.not_ge hi
  · intro v hv
    by_contra h
    rw [displaced_off T n j v g u (Ne.symm h)] at hv
    exact hb.not_ge hv

theorem disjoint_clusters {b : ℕ} (hb : 0 < b) (g : Aut K) (u : ℝ)
    (i i' : Supply T n j) (h : clusterOf T i ≠ clusterOf T i') :
    ¬ (b ≤ (fixedBatch T n j).delivered i g u ∧ b ≤ (fixedBatch T n j).delivered i' g u) := by
  intro hh
  have a := (active_cluster T n j hb g u).1
  exact h ((a i hh.1).trans (a i' hh.2).symm)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms delivered_off
#print axioms displaced_off
#print axioms active_cluster
#print axioms disjoint_clusters
