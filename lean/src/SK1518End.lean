import SK1516End
import SK1517End
import SK1512Present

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


open Erdos366.RegisterGate Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width)
open Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
open Real
set_option maxHeartbeats 2800000

abbrev symbols1518 := Fintype.card ↥d.positiveMass

def letter1518 : Alphabet d → Fin (symbols1518 d+1) :=
  Sum.elim (Sum.elim (fun i => (Fintype.equivFin ↥d.positiveMass i).succ)
    (fun _ => 0)) (fun _ => 0)

def bands1518 (current : ↥d.positiveMass → Labels E L) :
    Fin (symbols1518 d+1) → Labels E L :=
  Fin.cons ∅ (fun i => current ((Fintype.equivFin ↥d.positiveMass).symm i))

omit [IsGalois ℚ E] in
theorem lookup1518 (current : ↥d.positiveMass → Labels E L) (c : Alphabet d) :
    bands1518 d current (letter1518 d c) = now1512 d current c := by
  rcases c with (i|z)|z
  · simp [bands1518,letter1518,now1512]
  · rfl
  · rfl

def offset1518 := 1 + |log (d.mesh.z 0)|

def span1518 := offset1518 d + |log (d.mesh.z d.mesh.N)| + 1

omit [IsGalois ℚ E] in
theorem inside1518 (I : Band) (a : d.mesh.z 0 ≤ I.lo) (b : I.hi ≤ d.mesh.z d.mesh.N) :
    0 < offset1518 d + log I.lo ∧ offset1518 d + log I.hi < span1518 d := by
  have h₁ := log_le_log d.mesh.positive a
  have h₂ := log_le_log (I.pos.trans I.lt) b
  unfold span1518 offset1518
  constructor
  · linarith [neg_le_abs (log (d.mesh.z 0))]
  · linarith [le_abs_self (log (d.mesh.z d.mesh.N))]

omit [IsGalois ℚ E] in
theorem patterns1518 (J : List (Pair L E)) (nd : J.Nodup) (all : ∀ i, i ∈ J) :
    ∃ (current : ↥d.positiveMass → Labels E L)
      (T : Pair L E → Fin (symbols1518 d+1) → List (Entry L E)),
      (∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) ∧
      0 < offset1518 d ∧ offset1518 d < span1518 d ∧
      (∀ i s, Pattern left width (span1518 d) (T i s)) ∧
      (∀ i s, ∀ r ∈ T i s, (r.leaf,r.aut) = i) ∧
      (∀ i, T i 0 = []) ∧
      (∀ s, (J.flatMap (fun i => T i s)).Perm
        (list1502 0 (exp (offset1518 d)) (exp_pos _) (bands1518 d current s))) := by
  obtain ⟨current,hc,hb,hg,_⟩ := family1516 d
  have opt (s : Fin (symbols1518 d+1)) :
      ∃ P : Pair L E → List (Entry L E),
        (J.flatMap P).Perm
          (list1502 0 (exp (offset1518 d)) (exp_pos _) (bands1518 d current s)) ∧
        (∀ i, Pattern left width (span1518 d) (P i)) ∧
        (∀ i, ∀ r ∈ P i, (r.leaf,r.aut) = i) ∧
        (∀ i, bands1518 d current s = ∅ → P i = []) := by
    apply split1517 0 (offset1518 d) (span1518 d) J nd all
    · induction s using Fin.cases with
      | zero => simp [bands1518]
      | succ j =>
        intro l g I h
        simp only [bands1518,Fin.cons_succ] at h
        obtain ⟨a,b⟩ := hb _ _ _ _ h
        exact ⟨(inside1518 d I a b).1,(inside1518 d I a b).2.le⟩
    · induction s using Fin.cases with
      | zero => simp [bands1518]
      | succ j =>
        simp only [bands1518,Fin.cons_succ]
        exact hg _
  choose P hp using opt
  refine ⟨current,(fun i s => P s i),hc,?_,?_,fun i s => (hp s).2.1 i,
    fun i s => (hp s).2.2.1 i,fun i => (hp 0).2.2.2 i rfl,fun s => (hp s).1⟩
  · unfold offset1518
    positivity
  · unfold span1518
    linarith [abs_nonneg (log (d.mesh.z d.mesh.N))]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.symbols1518
#print axioms Erdos366.Skeleton.Neutral.letter1518
#print axioms Erdos366.Skeleton.Neutral.bands1518
#print axioms Erdos366.Skeleton.Neutral.lookup1518
#print axioms Erdos366.Skeleton.Neutral.offset1518
#print axioms Erdos366.Skeleton.Neutral.span1518
#print axioms Erdos366.Skeleton.Neutral.inside1518
#print axioms Erdos366.Skeleton.Neutral.patterns1518
