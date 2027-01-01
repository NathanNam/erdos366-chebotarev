import SK365Lines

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


open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
variable {M k t cap : ℕ} {X : ℝ}
set_option maxHeartbeats 1600000

theorem position365 (a d : Line k) (h : Grade.pos a = Grade.pos d) : a = d := by
  cases a <;> cases d <;> simp only [Grade.pos] at h
  · rfl
  · omega
  · omega
  · congr 1
    exact Fin.ext (by omega)

omit [IsGalois ℚ E] in
theorem lineOrder365 (A : Station E M) (R Q : Request E cap)
    (hh : R.h = Q.h) (hl : R.l = Q.l) (hb : R.b = Q.b)
    (hX : 192 ≤ X) (a d : Line k) (g : Aut E) (u : ℝ)
    (ho : Grade.pos a < Grade.pos d ∨
      Grade.pos a = Grade.pos d ∧ ∀ i, R.y i g ≤ Q.y i g) :
    A.rows R k a X g u ≤ A.rows Q k d X g u := by
  rcases ho with h|⟨h,hy⟩
  · exact separate365 A R Q hh hl hb g u hX a d h
  have ha := position365 a d h
  subst d
  exact sameLine365 A R Q hh hl hb g u hX a hy

omit [IsGalois ℚ E] in
theorem sorted365 {I J : Type} (T : Slots E M) (W : Batch T I J cap)
    (a d : Remaining I J k) (hA : W.site a.1 = W.site d.1)
    (hh : (W.job a.1).h = (W.job d.1).h)
    (hl : (W.job a.1).l = (W.job d.1).l)
    (hb : (W.job a.1).b = (W.job d.1).b)
    (hX : 192 ≤ X)
    (ho : Grade.pos a.2 < Grade.pos d.2 ∨
      Grade.pos a.2 = Grade.pos d.2 ∧
        ∀ g i, (W.job a.1).y i (anchor343 T g) ≤ (W.job d.1).y i (anchor343 T g))
    (g : Aut E) (u : ℝ) :
    sorted343 T W a X g u ≤ sorted343 T W d X g u := by
  rw [read343,read343]
  unfold Batch.scalar
  rw [hA]
  exact lineOrder365 _ _ _ hh hl hb hX _ _ (anchor343 T g) u
    (ho.imp_right (fun h => ⟨h.1,h.2 g⟩))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.position365
#print axioms Erdos366.Skeleton.Neutral.lineOrder365
#print axioms Erdos366.Skeleton.Neutral.sorted365
