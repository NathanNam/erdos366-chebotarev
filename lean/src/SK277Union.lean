import SK276Runs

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


/-- If the first colour lacks arbitrarily long runs for every fixed gap,
a long run of the union contains a prescribed stretch of the other colour. -/
theorem remove277 {f g : ℕ → Prop}
    (h : runs276 (fun k => f k ∨ g k)) (hf : ¬ runs276 f) : runs276 g := by
  obtain ⟨L,hl⟩ := h
  unfold runs276 at hf
  push Not at hf
  refine ⟨L, fun B N => ?_⟩
  obtain ⟨b,T,hh⟩ := hf (N+L)
  obtain ⟨t,ht,hg⟩ := hl (max B b) (T+N)
  obtain ⟨u,⟨hu,hu'⟩,hhole⟩ := hh t ((le_max_right ..).trans ht)
  refine ⟨u,(le_max_left ..).trans (ht.trans hu),?_⟩
  rintro j ⟨hj,hj'⟩
  obtain ⟨k,⟨hk,hk'⟩,hfg⟩ := hg j ⟨hu.trans hj,by omega⟩
  exact ⟨k,⟨hk,hk'⟩,hfg.resolve_left (hhole k ⟨hj.trans hk,by omega⟩)⟩

/-- From a finite cover of the successful bands, one fixed colour
still has arbitrarily late long runs of bounded gaps. -/
theorem finiteUnion277 {ι : Type} [Fintype ι] (f : ι → ℕ → Prop)
    (h : runs276 (fun k => ∃ i, f i k)) : ∃ i, runs276 (f i) := by
  have step (s : Finset ι) (hs : runs276 (fun k => ∃ i ∈ s, f i k)) :
      ∃ i, runs276 (f i) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨L,hl⟩ := hs
      obtain ⟨t,_,ht⟩ := hl 0 0
      obtain ⟨k,_,i,hi,_⟩ := ht t ⟨le_rfl,le_rfl⟩
      exact (Finset.notMem_empty i hi).elim
    | @insert i s _ ih =>
      by_cases hi : runs276 (f i)
      · exact ⟨i,hi⟩
      apply ih
      refine remove277 (f := f i) ?_ hi
      simpa only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left] using hs
  exact step Finset.univ (by simpa using h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.remove277
#print axioms Erdos366.Skeleton.Neutral.finiteUnion277
