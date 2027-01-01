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


/-- Align a common block of witnesses against every direction with
the delayed start of the interval forced by an absence of good indices. -/
theorem align278 {ι : Type} {good : ℕ → Prop} {high : ι → ℕ → Prop} {K : ℕ}
    (h : ∀ᶠ j : ℕ in atTop, ∀ L : ℕ, (∀ t ∈ Set.Icc j (j+K+L), ¬good t) →
        ∃ g, ∀ t ∈ Set.Icc (j+K) (j+K+L), high g t)
    {L : ℕ} (hw : ∀ B T : ℕ, ∃ t ≥ B, ∀ j ∈ Set.Icc t (t+T), ∀ g,
      ∃ k ∈ Set.Icc j (j+L), ¬high g k) :
    runs276 (fun k => 0 < k ∧ good k) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  refine ⟨K+L,?_⟩
  intro B T
  obtain ⟨t,ht,ht'⟩ := hw (B+n+1) (T+K)
  refine ⟨t,by omega,?_⟩
  rintro j ⟨hj,hj'⟩
  by_contra hbad
  have hmiss : ∀ a ∈ Set.Icc j (j+K+L), ¬good a := by
    rintro a ⟨ha,ha'⟩ hag
    exact hbad ⟨a,⟨ha,by omega⟩,by omega,hag⟩
  obtain ⟨g,hg⟩ := hn j (by omega) L hmiss
  obtain ⟨k,hk,hk'⟩ := ht' (j+K) ⟨by omega,by omega⟩ g
  exact hk' (hg k hk)

/-- With finitely many directions, failure of bounded-gap runs forces
one fixed direction to persist on arbitrarily late and long blocks. -/
theorem escape278 {ι : Type} [Fintype ι] [Nonempty ι]
    {good : ℕ → Prop} {high : ι → ℕ → Prop} {K : ℕ}
    (h : ∀ᶠ j : ℕ in atTop, ∀ L : ℕ, (∀ t ∈ Set.Icc j (j+K+L), ¬good t) →
        ∃ g, ∀ t ∈ Set.Icc (j+K) (j+K+L), high g t)
    (hno : ¬runs276 (fun k => 0 < k ∧ good k)) :
    ∃ g, ∀ B T : ℕ, ∃ t ≥ B, ∀ j ∈ Set.Icc t (t+T), high g j := by
  by_contra hbad
  push Not at hbad
  choose b l hl using hbad
  obtain ⟨B,hB⟩ := Finite.exists_le b
  obtain ⟨L,hL⟩ := Finite.exists_le l
  apply hno
  refine align278 h (L := L) ?_
  intro n T
  refine ⟨max n B,le_max_left ..,?_⟩
  intro j hj g
  obtain ⟨k,⟨hk,hk'⟩,hn⟩ := hl g j ((hB g).trans ((le_max_right ..).trans hj.1))
  exact ⟨k,⟨hk,hk'.trans (Nat.add_le_add_left (hL g) j)⟩,hn⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.align278
#print axioms Erdos366.Skeleton.Neutral.escape278
