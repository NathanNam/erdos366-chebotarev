import SK362Sym
import SK361End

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
theorem graded362 (o : Coord n S → ℕ)
    (e : {i // b ≤ o i} ≃ {i // b ≤ finalOrders f n g u i})
    (r C : Option S → ℕ) (hr : Function.Injective r)
    (hs : ∀ (i : {i // b ≤ o i}) t, C (block i.val) < C (block t) →
      reRows362 U w F g u b o e i t = 0)
    (hsym : ∀ t, r none < r t → C none < C t)
    (hfix : ∀ i : Fin (n+1), ∀ hi : b ≤ o (.inl i), (e ⟨.inl i,hi⟩).val = .inl i)
    (hf : ∀ s, b ≤ o (.inr s) → ∀ t, r (some s) < r (block t) →
       C (some s) < C (block t) ∨ ∃ a, t = .inr a ∧ b ≤ o t)
    (h : ∀ d : Pairing (fun i => q i g u) o b,
      rawDet (mix354 U w ∘ F.old) x y F.c F.d g _ _ _ d ≠ 0) :
    ∀ t, Graded (priorities n r)
      (level E (mix354 U w ∘ F.old) (fun a => q a g u) b) t =
      Submodule.span E {v | ∃ i, b ≤ o i ∧ priorities n r i = t ∧
        (monomials S n x y F.c F.d g).row i = v} := by
  have he := e.trans (F.rows.basis g u hu b hb).reindex
  refine (Grade.complete (mono_independent S n F.det g) (Fintype.card_congr he.symm) ?_).2
  rintro (i|s) hi
  · exact symHead362 U w F g u hu b hb o e r C hr hs hsym i hi (hfix i hi)
  · exact heads361 x y F.c F.d g C r _ o b hr _
      (membership362 U w F g u hu b hb o e) hs
      (pivot362 U w F g u hu b hb o e h) hf s hi


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.graded362
