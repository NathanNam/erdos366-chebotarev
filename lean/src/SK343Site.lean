import SK329End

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


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open Station
variable {M j k Z : ℕ} (T : Slots E M)

set_option maxHeartbeats 480000
omit [IsGalois ℚ E] in
theorem sameSite343 {g h : Aut E} (he : T.label g = T.label h) :
    place T g = place T h := by
  have ht : (place T g).T = (place T h).T := (place_T T g).trans (place_T T h).symm
  have ha : (place T g).a = (place T h).a := by
    have eg := center T g
    have eh := center T h
    simp only [Station.side,Station.tag,place_T,he,ite_true] at eg eh
    have cop : M.Coprime (T.label h) := T.prime.coprime_iff_not_dvd.mpr
      (fun r => (T.lt h).not_ge (Nat.le_of_dvd (T.pos h) r))
    exact (Nat.ModEq.cancel_right_of_coprime cop
      (show (place T g).a*T.label h ≡ (place T h).a*T.label h [MOD M] from
        eg.trans eh.symm)).eq_of_lt_of_lt (place T g).lt (place T h).lt
  generalize place T g = A, place T h = B at *
  cases A
  cases B
  congr

def pull343 (R : Request E Z) (a : Aut E → Aut E) : Request E Z where
  h := R.h
  l := R.l
  b := R.b
  y i g := R.y i (a g)
  above := R.above
  low i g := R.low i (a g)
  high i g := R.high i (a g)
  ordered := R.ordered
  bound := R.bound

omit [IsGalois ℚ E] in
theorem rows343 (A : Station E M) (R : Request E Z) (a : Aut E → Aut E)
    (g : Aut E) (ha : A.T.label (a g) = A.T.label g) (l : Line k) (X u : ℝ) :
    A.rows (pull343 R a) k l X g u = A.rows R k l X (a g) u := by
  have ext (q : Port → ℕ) : A.extn q X g u = A.extn q X (a g) u := by
    simp only [Station.extn,Slots.wave,truncatedAt,Slots.index,ha]
  cases l with
  | none =>
    simp only [Station.rows,Option.elim,pull343]
    exact ext R.b
  | some t =>
    have core : A.core ((pull343 R a).debit k t.val) g u =
        A.core (R.debit k t.val) (a g) u := by
      have hit (i : Port) : A.hit i g u ↔ A.hit i (a g) u := by
        simp only [Station.hit,Station.side,Station.tag,ha]
      by_cases hh : ∃ i : Port, A.hit i g u
      · obtain ⟨i,hi⟩ := hh
        rw [Station.core_on hi,Station.core_on ((hit i).mp hi)]
        rfl
      · have hg : ∀ i, ¬ A.hit i g u := fun i hi => hh ⟨i,hi⟩
        have hh' : ∀ i, ¬ A.hit i (a g) u := fun i hi => hg i ((hit i).mpr hi)
        rw [Station.core_off hg,Station.core_off hh']
    simp only [Station.rows,Option.elim,Station.emitted,Pi.add_apply,Station.fresh]
    exact congrArg₂ Nat.add core (ext (R.next k (t.val+1)))

def anchor343 (g : Aut E) : Aut E :=
  (show ∃ h, T.label h = T.label g from ⟨g,rfl⟩).choose

omit [IsGalois ℚ E] in
theorem label343 (g : Aut E) : T.label (anchor343 T g) = T.label g :=
  (show ∃ h, T.label h = T.label g from ⟨g,rfl⟩).choose_spec

omit [IsGalois ℚ E] in
theorem const343 {g h : Aut E} (he : T.label g = T.label h) : anchor343 T g = anchor343 T h := by
  have h : (fun x => T.label x = T.label g) = (fun x => T.label x = T.label h) := by rw [he]
  unfold anchor343
  exact (show ∀ (p q : Aut E → Prop) (a : ∃ x, p x) (b : ∃ x, q x),
    p = q → a.choose = b.choose by intros p q a b e; subst q; rfl) _ _ _ _ h

variable {I J : Type} (W : Batch T I J Z)
def sorted343 (l : Remaining I J k) (X : ℝ) :=
  (W.site l.1).rows (pull343 (W.job l.1) (anchor343 T)) k l.2 X

omit [IsGalois ℚ E] in
theorem read343 (l : Remaining I J k) (X : ℝ) (g : Aut E) (u : ℝ) :
    sorted343 T W l X g u = W.scalar k X l (anchor343 T g) u :=
  rows343 _ _ _ _ (by rw [W.site_label,label343]) _ _ _

omit [IsGalois ℚ E] in
theorem labelOnly343 (l : Remaining I J k) (X : ℝ) :
    LabelProfile T (sorted343 T W l X) := by
  intro u g h he
  apply congrArg (Nat.cast : ℕ → ℝ)
  rw [read343,read343,const343 T he]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sameSite343
#print axioms Erdos366.Skeleton.Neutral.pull343
#print axioms Erdos366.Skeleton.Neutral.rows343
#print axioms Erdos366.Skeleton.Neutral.anchor343
#print axioms Erdos366.Skeleton.Neutral.label343
#print axioms Erdos366.Skeleton.Neutral.const343
#print axioms Erdos366.Skeleton.Neutral.sorted343
#print axioms Erdos366.Skeleton.Neutral.read343
#print axioms Erdos366.Skeleton.Neutral.labelOnly343
