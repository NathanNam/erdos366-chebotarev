import SK1694Chart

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


open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder Erdos366.Columns OAI.NumberTheory.Beal.Profile
open Real Finset Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 1500000
set_option maxRecDepth 19000
omit [IsGalois ℚ E]
variable {k e : ℕ} (B : Board L E G k e) (u : Fin (lengthOf B) → ℝ)
    (picks : Picks G) (m : Fin G) {C κ : ℝ} (hc : 1 ≤ C) (cb : Caps B C) (hκ : 0 < κ)

theorem inside1694 :
    let D := Sum.elim (older1694 d B u picks m hc cb hκ) (newer1694 d B u m κ hκ)
    ∀ i j, i ≠ j → site1694 d B picks m i = site1694 d B picks m j →
      Disjoint (D i : Set ℝ) (D j : Set ℝ) := by
  intro D
  rintro ((a|b)|c) ((i|j)|k') hn he
  · change candidate _ (left1694 m a.1) _ = candidate _ (left1694 m i.1) _ at he
    have ha := (candidate_injective _ he).1
    have ht : a.1 = i.1 := Subtype.ext (Fin.ext (congrArg (fun x : Fin G => x.val) ha))
    exact same1568 d _ (pos1579 d B u (left1694 m) (picks ∘ left1694 m) hκ)
      (fun e => hn (congrArg Sum.inl (congrArg Sum.inl e))) ht
  · exact (extraOther1577 B (left1694 m a.1) (picks _) j.val he).elim
  · change candidate _ (left1694 m a.1) _ = candidate _ m _ at he
    exact a.1.property.ne (congrArg Fin.val (candidate_injective _ he).1) |>.elim
  · exact (extraOther1577 B (left1694 m i.1) (picks _) b.val he.symm).elim
  · exact (hn (congrArg Sum.inl (congrArg Sum.inr (Subtype.ext (extraUnique1577 B he))))).elim
  · exact (extraOther1577 B m k'.1 b.val he.symm).elim
  · change candidate _ m _ = candidate _ (left1694 m i.1) _ at he
    exact i.1.property.ne (congrArg Fin.val (candidate_injective _ he).1.symm) |>.elim
  · exact (extraOther1577 B m c.1 j.val he).elim
  · change candidate _ m c.1 = candidate _ m k'.1 at he
    exact same1568 d _ (pos1579 d B u (fun _ : Fin (G^2) => m) id hκ)
      (fun e => hn (congrArg Sum.inr e)) (candidate_injective _ he).2

theorem separated1694 (hw : 2 * span1518 d ≤ (G:ℝ)) {p : ℝ}
    (hp : 0 < p) (ht : Injects G (log p) u) :
    let D := Sum.elim (older1694 d B u picks m hc cb hκ) (newer1694 d B u m κ hκ)
    (∀ i j, i ≠ j → Disjoint (D i : Set ℝ) (D j : Set ℝ)) ∧
      ∃ Y : Set ℝ, IsBand Y ∧ SimpleBand p Y ∧ ∀ i, (D i : Set ℝ) ⊆ Y := by
  intro D
  have box := slot1694 d B u picks m hc cb hκ hw
  have sep := separated1565 Finset.univ D (site1694 d B picks m) hp ht (c:=log κ)
    (fun i _ => box i) (fun i _ j _ => inside1694 d B u picks m hc cb hκ i j)
  obtain ⟨Y,band,simple,sub⟩ := windows1565 Finset.univ D (site1694 d B picks m) hp ht (c:=log κ)
    (fun i _ => box i)
  exact ⟨fun i j => sep i (mem_univ i) j (mem_univ j),Y,band,simple,fun i => sub i (mem_univ i)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inside1694
#print axioms Erdos366.Skeleton.Neutral.separated1694
