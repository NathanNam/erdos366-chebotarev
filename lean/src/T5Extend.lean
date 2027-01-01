import T5Data

namespace Erdos366.Prices.Tap
open Erdos366.Prices.Body Erdos366.Prices.Cone Erdos366.Prices.Mixing
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K X D : Type} [Field K] {v : AbsoluteValue K ℝ}

variable {F : X → K} {f : X → D} {A : Finset Plane} {L : Layout Plane X}

theorem copies_ne (hn : F ≠ 0) (f : X → D) (B : Finset Plane) : copies F f B ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  intro h
  apply hi
  simpa [copies] using congrFun h (i,fun _ => f i)

theorem readable_more (hr : Readable L F f A) (B : Finset Plane) :
    Readable (L.prod (sites B D)) (copies F f B) (fun z => f z.1) (A ∪ B) := by
  intro a ha
  rcases Finset.mem_union.mp ha with h|h
  · obtain ⟨g,hg,he⟩ := hr a h
    refine ⟨fun z => g z.1,fun _ _ e => hg _ _ e.1,fun z hz => he z.1 ?_⟩
    intro heq
    exact hz (by simp [copies, heq])
  · let j : ↥B := ⟨a,h⟩
    refine ⟨fun z => z.2 j,fun _ _ e => e.2 j rfl,fun z hz => ?_⟩
    have hread : ∀ i, z.2 i = f z.1 := by
      by_contra hn
      exact hz (ite_eq_right hn)
    exact (hread j).symm

theorem readable_cut {C : Cuts X} (hr : Readable C.full F f A) (n : ℕ) :
    Readable (C.lay n) (F ∘ C.inc n) (f ∘ C.inc n) A := by
  intro a ha
  obtain ⟨g,hg,he⟩ := hr a ha
  exact ⟨g ∘ C.inc n,cut_at hg n,fun _ hx => he _ hx⟩

theorem copies_decay [Fintype D] {C : Cuts X} (hF : C.Decay v F) (f : X → D)
    (B : Finset Plane) : (C.prod (finiteCut (sites B D))).Decay v (copies F f B) := by
  obtain ⟨ε,hε,c,hc⟩ := hF
  refine ⟨ε,hε,c,fun x => ?_⟩
  change v (copies F f B x) ≤ Real.exp (c - ε * (C.size x.1 + 0))
  rw [add_zero, copies]
  split
  · exact hc _
  · rw [map_zero]
    exact (Real.exp_pos _).le

end
end Erdos366.Prices.Tap
