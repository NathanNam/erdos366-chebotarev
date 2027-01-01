import SK343Site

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

variable (e : Equiv.Perm (Aut E)) (he : ∀ g, T.label (e g) = T.label g)

def move343 (n j : ℕ) : Equiv.Perm (Move E n j) :=
  e.prodCongr (Equiv.refl _)

def lower343 (n j : ℕ) :
    Equiv.Perm (Lowering (Supply T n j) (Move E n j)) :=
  Equiv.sumCongr
    ((Equiv.sumCongr (Equiv.refl _) (move343 e n j)).prodCongr (Equiv.refl _)) (move343 e n j)

def perm343 (n j k : ℕ) :
    Equiv.Perm (Remaining (Supply T n j) (Move E n j) k) :=
  (lower343 T e n j).prodCongr (Equiv.refl _)

include he in
omit [IsGalois ℚ E] in
theorem site343 (l : Lowering (Supply T n j) (Move E n j)) :
    (fixedBatch T n j).site (lower343 T e n j l) = (fixedBatch T n j).site l := by
  rcases l with (⟨(a|v),b⟩|v)
  · rfl
  · exact sameSite343 T (he v.1)
  · exact sameSite343 T (he v.1)

omit [IsGalois ℚ E] in
theorem job343 (l : Lowering (Supply T n j) (Move E n j)) :
    pull343 ((fixedBatch T n j).job (lower343 T e n j l)) e = (fixedBatch T n j).job l := by
  have eq {c : ℕ} {R S : Request E c} (hh : R.h = S.h) (hl : R.l = S.l)
      (hb : R.b = S.b) (hy : ∀ i g, R.y i g = S.y i g) : R = S := by
    have h := funext fun i => funext (hy i)
    cases R
    cases S
    congr
  have ho (v : Move E n j) (s : Bool) (g : Aut E) :
      (offer (Clock.all E n j) (dyad_bounds (2*n)).2.1 (move343 e n j v) s).high (e g) =
        (offer (Clock.all E n j) (dyad_bounds (2*n)).2.1 v s).high g := by
    let b := ((Clock.all E n j).phase v.1 v.2.2.1.val v.2.2.2).up
    change (if e g = e v.1 then b else !b) = (if g = v.1 then b else !b)
    rw [Equiv.apply_eq_iff_eq]
  rcases l with (⟨(a|v),b⟩|v)
  · cases b <;> rfl
  · cases b
    · rfl
    refine eq rfl rfl rfl ?_
    intro i g
    let A := offer (Clock.all E n j) (dyad_bounds (2*n)).2.1 v true
    exact congrArg (fun a : Bool => if a then A.top i else A.H i) (ho v true g)
  · refine eq rfl rfl rfl ?_
    intro i g
    let A := offer (Clock.all E n j) (dyad_bounds (2*n)).2.1 v false
    exact congrArg (fun a : Bool => if a then A.H i else A.L i) (ho v false g)

include he in
omit [IsGalois ℚ E] in
theorem fibre343 (l : Remaining (Supply T n j) (Move E n j) k)
    (X : ℝ) (g : Aut E) (u : ℝ) :
    (fixedBatch T n j).scalar k X (perm343 T e n j k l) (e g) u =
      (fixedBatch T n j).scalar k X l g u := by
  let W := fixedBatch T n j
  let r := lower343 T e n j l.1
  have hv := rows343 (W.site r) (W.job r) e g (by rw [W.site_label,he]) l.2 X u
  change (W.site r).rows (W.job r) k l.2 X (e g) u =
    (W.site l.1).rows (W.job l.1) k l.2 X g u
  rw [← hv]
  unfold W r
  rw [site343 T e he,job343 T e]

include he in
omit [IsGalois ℚ E] in
theorem recover343 (l : Remaining (Supply T n j) (Move E n j) k)
    (X : ℝ) (g : Aut E) (hg : e (anchor343 T g) = g) (u : ℝ) :
    sorted343 T (fixedBatch T n j) l X g u =
      (fixedBatch T n j).scalar k X (perm343 T e n j k l) g u := by
  have h := fibre343 T e he l X (anchor343 T g) u
  rw [hg] at h
  exact (read343 T _ _ _ _ _).trans h.symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.move343
#print axioms Erdos366.Skeleton.Neutral.lower343
#print axioms Erdos366.Skeleton.Neutral.perm343
#print axioms Erdos366.Skeleton.Neutral.site343
#print axioms Erdos366.Skeleton.Neutral.job343
#print axioms Erdos366.Skeleton.Neutral.fibre343
#print axioms Erdos366.Skeleton.Neutral.recover343
