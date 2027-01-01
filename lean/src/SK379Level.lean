import SK379Raw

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


open Global366.SlotEnergy.Component
open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

open Global366.SlotEnergy.Component.Splice Global366.SlotEnergy.Component.Splice.Cross
open Census Masked LiftChain NumberField Finset Interlace
variable {K : Type} [Field K] [NumberField K] {M j : ℕ}
open Net
set_option maxHeartbeats 5800000
variable (T : Slots K M)

theorem level_eq379 {e f : Event (Aut K)} (he : e.l ≤ n) (hf : f.l ≤ n) :
    level379 T n e = level379 T n f ↔
      T.label e.who = T.label f.who ∧ e.l = f.l ∧ e.up = f.up := by
  have he' := bound379 T he
  have hf' := bound379 T hf
  constructor
  · intro h
    have ha : raw379 T e = raw379 T f ∧ e.up = f.up := by
      cases hu : e.up <;> cases hv : f.up <;> simp [level379,hu,hv] at h ⊢ <;> omega
    have hl : e.l = f.l := by
      rcases lt_trichotomy e.l f.l with h|h|h
      · exact ((below379 T h).ne ha.1).elim
      · exact h
      · exact ((below379 T h).ne ha.1.symm).elim
    refine ⟨?_,hl,ha.2⟩
    have hr := ha.1
    unfold raw379 at hr
    rw [hl] at hr
    exact Nat.add_left_cancel hr
  · rintro ⟨hw,hl,hu⟩
    simp only [level379,raw379,hw,hl,hu]

def number379 (v : Move K n j) : ℕ :=
  2*level379 T n (action n v.2.2.1 v.1 v.2.2.2) +
    if ((Clock.all K n j).phase v.1 v.2.2.1.val v.2.2.2).need v.2.1 then 1 else 0

def score379 (v : Option (Move K n j)) := v.elim (2*mid379 M n) (number379 T)

theorem height379 (v : Move K n j) :
    (action n v.2.2.1 v.1 v.2.2.2).l ≤ n :=
  ((mesh_mono n j v.2.2.1.isLt.le).trans_eq
    (mesh_end n j (Nat.zero_lt_of_lt v.2.2.1.isLt))).trans (Nat.div_le_self _ _)

theorem phase_eq379 (hm : StrictMono (mesh n j)) (v w : Move K n j) :
    number379 T v = number379 T w ↔ phase370 T v = phase370 T w := by
  have h := level_eq379 T (height379 v) (height379 w)
  change _ ↔ T.label v.1 = T.label w.1 ∧ mesh n j v.2.2.1.val = mesh n j w.2.2.1.val ∧
    v.2.2.2 = w.2.2.2 at h
  rw [hm.injective.eq_iff,Fin.val_inj] at h
  unfold number379 phase370
  simp only [Prod.mk.injEq]
  have heq (a b : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] :
      2*a + (if P then 1 else 0) = 2*b + (if Q then 1 else 0) ↔ a = b ∧ P = Q := by
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP,hQ] <;> omega
  rw [heq,h]
  tauto

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.level_eq379
#print axioms Erdos366.Skeleton.Neutral.number379
#print axioms Erdos366.Skeleton.Neutral.score379
#print axioms Erdos366.Skeleton.Neutral.height379
#print axioms Erdos366.Skeleton.Neutral.phase_eq379
