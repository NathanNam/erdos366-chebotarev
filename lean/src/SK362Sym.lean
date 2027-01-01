import SK362Cut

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component
open Finset
set_option maxHeartbeats 2000000
variable {I J K : Type} [Field K] [Fintype J]
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
variable {V : Type} [AddCommGroup V] [Module K V] [Fintype I]

variable (U : S → S → Prop) (w : S → S → ℕ)
  {q : P → Profile (Aut E)} {f : S → Profile (Aut E)} (F : Global366.SlotEnergy.Component.Plan x y n q f)
  (g : Aut E) (u : ℝ) (hu : 0 < u) (b : ℕ) (hb : 0 < b)


include hu hb in
omit [IsGalois ℚ E] in
theorem symHead362 (o : Coord n S → ℕ)
    (e : {i // b ≤ o i} ≃ {i // b ≤ finalOrders f n g u i})
    (r C : Option S → ℕ) (hr : Function.Injective r)
    (hs : ∀ (i : {i // b ≤ o i}) t, C (block i.val) < C (block t) →
      reRows362 U w F g u b o e i t = 0)
    (hsym : ∀ t, r none < r t → C none < C t)
    (i : Fin (n+1)) (hi : b ≤ o (.inl i))
    (h : (e ⟨.inl i,hi⟩).val = .inl i) :
    Grade.Head (priorities n r)
      (level E (mix354 U w ∘ F.old) (fun a => q a g u) b) (.inl i)
      ((monomials S n x y F.c F.d g).row (.inl i)) := by
  let s : {i // b ≤ o i} := ⟨.inl i,hi⟩
  have h' : 0 < finalOrders f n g u (.inl i) := by
    rw [← h]
    exact hb.trans_le (e s).property
  refine ⟨_,membership362 U w F g u hu b hb o e s,fun t ht => hs s t (hsym _ ht),?_⟩
  funext t
  rw [piece_apply]
  split
  · next hh =>
    have h₁ : block t = none := hr hh
    cases t with
    | inr a => cases h₁
    | inl a =>
      change F.rows.finalRows g u (e s).val (.inl a) = monomials S n x y F.c F.d g (.inl i) (.inl a)
      rw [show (e s).val = .inl i from h]
      exact F.on_block g u hu _ _ h' rfl
  · next hh =>
    exact (mono_other g (.inl i) t (fun h₀ => hh (congrArg r h₀.symm))).symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.symHead362
