import SK1510End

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


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
set_option maxHeartbeats 3000000
set_option maxRecDepth 14500
variable {β : Type} {k e : ℕ}
  (B : Board β E G k e) (s : Fin (k+1)) (a : Fin G) (j : Fin (G^2))

variable (signs : Signs G k) (picks : Picks G)
  (t : Fin (lengthOf B) → ℝ) {C : ℝ}

def original1511 := B.J.flatMap (fun i => B.P i s)

def distinct1511 : Prop := ∀ c, (original1511 B c).Nodup

def oldRaw1511 := initial B signs picks a.val ++ commonFills1510 B a

omit [IsGalois ℚ E] in
theorem requestMap1511 :
    requested1510 B s a j = (original1511 B s).map (Prod.mk (candidate (budget B.J B.P e k) a j)) := by
  rw [original1511,List.map_flatMap]
  rfl

omit [IsGalois ℚ E] in
theorem requestNd1511 (h : distinct1511 B) : (requested1510 B s a j).Nodup := by
  rw [requestMap1511]
  exact (h s).map (fun _ _ he => congrArg Prod.snd he)

omit [IsGalois ℚ E] in
theorem fillsNd1511 : (commonFills1510 B a).Nodup := by
  apply (nodup1510 B k le_rfl).map_on
  intro v hv w hw h
  exact distinct_slots B.all B.he a ((mem1510 B k v).mp hv) ((mem1510 B k w).mp hw)
    (congrArg Prod.fst h)

omit [IsGalois ℚ E] in
theorem fillsOwner1511 (r : Erdos366.Phases.Raw (lengthOf B) β E)
    (hr : r ∈ commonFills1510 B a) :
    owner G (budget B.J B.P e k) r.1 = a ∧ candidate (budget B.J B.P e k) a j < r.1 := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  refine ⟨owner_mark _ _ _,candidate_before B.all B.he a j ((mem1510 B k v).mp hv)⟩

omit [IsGalois ℚ E] in
theorem previous1511 (hc : 1 ≤ C) (cap : Caps B C)
    (r : Erdos366.Phases.Raw (lengthOf B) β E) (hr : r ∈ initial B signs picks a.val) :
    candidate (budget B.J B.P e k) a j < r.1 ∧ r ∉ commonFills1510 B a := by
  have h : owner G (budget B.J B.P e k) r.1 < a :=
    ((before_level B signs picks 0 hc cap a.val a.isLt.le).2 r hr).2.1
  refine ⟨owner_lt (by unfold candidate; rw [owner_mark]; exact h),?_⟩
  intro h'
  exact (ne_of_lt h) (fillsOwner1511 B a j r h').1

omit [IsGalois ℚ E] in
theorem oldNd1511 (hc : 1 ≤ C) (cap : Caps B C)
    (h : (initial B signs picks a.val).Nodup) : (oldRaw1511 B a signs picks).Nodup := by
  exact h.append (fillsNd1511 B a) fun _ hr =>
    (previous1511 B a (picks a) signs picks hc cap _ hr).2

omit [IsGalois ℚ E] in
theorem historyNd1511 (hc : 1 ≤ C) (cap : Caps B C) (h : distinct1511 B)
    (m : ℕ) (hm : m ≤ G) : (initial B signs picks m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    let z : Fin G := ⟨m,hm⟩
    apply (install1510 B z signs picks).nodup_iff.mpr
    refine (requestNd1511 B (signs z) z (picks z) h).append
      (oldNd1511 B z signs picks hc cap (ih (by omega))) ?_
    intro r hr h'
    rw [requestMap1511] at hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp h' with hh|hh
    · exact (lt_irrefl _) (previous1511 B z (picks z) signs picks hc cap _ hh).1
    · exact (lt_irrefl _) (fillsOwner1511 B z (picks z) _ hh).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.original1511
#print axioms Erdos366.Skeleton.Neutral.distinct1511
#print axioms Erdos366.Skeleton.Neutral.oldRaw1511
#print axioms Erdos366.Skeleton.Neutral.requestMap1511
#print axioms Erdos366.Skeleton.Neutral.requestNd1511
#print axioms Erdos366.Skeleton.Neutral.fillsNd1511
#print axioms Erdos366.Skeleton.Neutral.fillsOwner1511
#print axioms Erdos366.Skeleton.Neutral.previous1511
#print axioms Erdos366.Skeleton.Neutral.oldNd1511
#print axioms Erdos366.Skeleton.Neutral.historyNd1511
