import SK322End
import LevelBatch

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
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.GainLink.Packet
variable {M Z k j cap : ℕ} {I J : Type} (T : Slots E M)

/-- The only additional information beyond the cyclotomic residue
is whether the automorphism equals the specified move index. -/
def singled323 (f : Aut E → ℝ → ℕ) (h : Aut E) : Prop :=
  ∀ g r : Aut E, T.label g = T.label r → (g = h ↔ r = h) → ∀ u, f g u = f r u

omit [IsGalois ℚ E] in
theorem station323 (W : Batch T I J Z) (k : ℕ) (X : ℝ) (a : Lowering I J)
    (l : Station.Line k) (g r : Aut E) (he : T.label g = T.label r)
    (hy : ∀ i, (W.job a).y i g = (W.job a).y i r) (u : ℝ) :
    W.scalar k X (a,l) g u = W.scalar k X (a,l) r u := by
  have hw : (W.site a).T.label g = (W.site a).T.label r := by rw [W.site_label,he]
  refine emit322 _ _ _ _ _ _ _ hw ?_
  intro t _ i
  simp only [Request.debit,Request.gap,hy]

variable (C : Clock E n) (hc : 2*n ≤ Z) (X : ℝ)

omit [IsGalois ℚ E] in
theorem initial323 (a : Axis T × Fin (n+1)) (b : Bool) (l : Station.Line k) :
    LabelProfile T ((batch T C hc j).scalar k X (.inl (.inl a,b),l)) := by
  intro u g r he
  apply congrArg (Nat.cast : ℕ → ℝ)
  refine station323 T _ _ _ _ _ _ _ he ?_ u
  intro i
  cases b <;> rfl

omit [IsGalois ℚ E] in
theorem move323 (v : Move E n j) (b : Bool) (l : Station.Line k) :
    singled323 T ((batch T C hc j).scalar k X (.inl (.inr v,b),l)) v.1 := by
  intro g r he h u
  refine station323 T _ _ _ _ _ _ _ he ?_ u
  intro i
  cases b
  · rfl
  · let A := offer C hc v true
    have hhi : A.high g = A.high r := by
      by_cases hg : g = v.1
      · rw [hg,h.mp hg]
      · have hr := mt h.mpr hg
        simp only [A,offer,Change.ask,ite_eq_right hg,ite_eq_right hr]
    exact congrArg (fun b : Bool => if b then A.top i else A.H i) hhi

omit [IsGalois ℚ E] in
theorem absorb323 (v : Move E n j) (l : Station.Line k) :
    singled323 T ((batch T C hc j).scalar k X (.inr v,l)) v.1 := by
  intro g r he h u
  refine station323 T _ _ _ _ _ _ _ he ?_ u
  intro i
  simp only [Batch.job,Sink.Exchange.batch,absorb,Ask.goal,offer,Change.ask,h]

omit [IsGalois ℚ E] in
theorem shape323 (hk : 0 < k)
    (a : Remaining (Supply T n j) (Move E n j) k) :
    LabelProfile T ((batch T C hc j).scalar k X a) ∨
      ((∃ t : Fin (2*k), a.2 = some t ∧ t.val < k) ∧
        ∃ h, singled323 T ((batch T C hc j).scalar k X a) h) := by
  by_cases ha : included322 a
  · exact Or.inl (batch322 _ hk X a ha)
  have ht : ∃ t : Fin (2*k), a.2 = some t ∧ t.val < k := by
    by_contra! hh
    exact ha (Or.inl hh)
  rcases a with ⟨(⟨(b|v),c⟩|v),l⟩
  · exact Or.inl (initial323 T C hc X b c l)
  · exact Or.inr ⟨ht,v.1,move323 T C hc X v c l⟩
  · exact Or.inr ⟨ht,v.1,absorb323 T C hc X v l⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.singled323
#print axioms Erdos366.Skeleton.Neutral.station323
#print axioms Erdos366.Skeleton.Neutral.initial323
#print axioms Erdos366.Skeleton.Neutral.move323
#print axioms Erdos366.Skeleton.Neutral.absorb323
#print axioms Erdos366.Skeleton.Neutral.shape323
