import SK321End
import SupplyBatch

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


open Erdos366.Skeleton.ShortRows Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.GainLink.Packet
variable {M Z k cap : ℕ} {I J : Type} {T : Slots E M}

omit [IsGalois ℚ E] in
theorem emit322 (A : Station E M) (R : Request E cap) (j : Station.Line k)
    (X : ℝ) (g h : Aut E) (u : ℝ) (he : A.T.label g = A.T.label h)
    (hd : ∀ t : Fin (2*k), j = some t → ∀ i : Port,
      R.debit k t.val i g = R.debit k t.val i h) :
    A.rows R k j X g u = A.rows R k j X h u := by
  have ext (q : Port → ℕ) : A.extn q X g u = A.extn q X h u := by
    simp only [Station.extn,Slots.wave,truncatedAt,Slots.index,he]
  cases j with
  | none =>
    simp only [Station.rows,Option.elim]
    exact ext R.b
  | some t =>
    have core : A.core (R.debit k t.val) g u = A.core (R.debit k t.val) h u := by
      have hit (i : Port) : A.hit i g u ↔ A.hit i h u := by
        simp only [Station.hit,Station.side,Station.tag,he]
      by_cases hh : ∃ i : Port, A.hit i g u
      · obtain ⟨i,hi⟩ := hh
        rw [Station.core_on hi,Station.core_on ((hit i).mp hi)]
        exact hd t rfl i
      · have hg : ∀ i, ¬ A.hit i g u := fun i hi => hh ⟨i,hi⟩
        have hh' : ∀ i, ¬ A.hit i h u := fun i hi => hg i ((hit i).mpr hi)
        rw [Station.core_off hg,Station.core_off hh']
    simp only [Station.rows, Option.elim, Station.emitted, Pi.add_apply, Station.fresh]
    exact congrArg₂ Nat.add core (ext (R.next k (t.val+1)))

omit [IsGalois ℚ E] in
theorem tail322 (R : Request E cap) (hk : 0 < k) {t : ℕ} (ht : k ≤ t)
    (i : Port) (g h : Aut E) :
    R.debit k t i g = R.debit k t i h := by
  have e (s : ℕ) (hs : k ≤ s) : R.gap k s i g = R.gap k s i h :=
    Nat.add_left_cancel ((R.after_turn hk hs i g).trans (R.after_turn hk hs i h).symm)
  rw [Request.debit,Request.debit,e _ ht,e (t+1) (by omega)]

def included322 (a : Remaining I J k) : Prop :=
  (∀ t : Fin (2*k), a.2 = some t → k ≤ t.val) ∨
  ∃ i : I, a.1 = Sum.inl (i,false)

omit [IsGalois ℚ E] in
theorem batch322 (W : Batch T I J Z) (hk : 0 < k) (X : ℝ)
    (a : Remaining I J k) (ha : included322 a) :
    LabelProfile T (W.scalar k X a) := by
  intro u g h he
  have hw : (W.site a.1).T.label g = (W.site a.1).T.label h := by rw [W.site_label,he]
  apply congrArg (Nat.cast : ℕ → ℝ)
  refine emit322 _ _ _ _ _ _ _ hw ?_
  intro t ht i
  rcases ha with e|⟨b,hb⟩
  · exact tail322 _ hk (e t ht) i _ _
  · simp [hb,Batch.job,Ask.surplus,Request.debit,Request.gap,Ask.first]

theorem rows322 (W : Batch T I J Z) (hk : 0 < k) (X : ℝ)
    (a : Remaining I J k) (ha : included322 a)
    (D : Mesh) (F : Family E) (i : S) (h : d.scalar i = W.scalar k X a)
    (hD : partition d D) {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ δ ∈ Set.Ioo 0 b, ∀ᶠ j : ℕ in atTop, ∀ σ : Gal(E/ℚ),
      atBand d F D (some i) σ η (Real.exp δ) j :=
  labels321 d T D i F hD (h.symm ▸ batch322 W hk X a ha) hη

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.emit322
#print axioms Erdos366.Skeleton.Neutral.tail322
#print axioms Erdos366.Skeleton.Neutral.included322
#print axioms Erdos366.Skeleton.Neutral.batch322
#print axioms Erdos366.Skeleton.Neutral.rows322
