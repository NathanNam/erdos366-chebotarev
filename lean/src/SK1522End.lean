import SK1512Translation
import SK1518End
import SK1519End
import SK1521End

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
open Erdos366.Phases Real
set_option maxHeartbeats 2800000

abbrev degree1522 (E : Type) [Field E] [NumberField E] :=
  Fintype.card (Gal(E/ℚ))

omit [IsGalois ℚ E] [Fintype L] in
theorem reheight1522 (G : ℕ) (θ : ℝ) (U : Labels E L) :
    (list1502 0 (exp θ) (exp_pos _) U).map (stamp1519 G) =
      list1502 G (exp θ) (exp_pos _) U := by
  rw [list1502,list1502,List.map_map]
  rfl

omit [IsGalois ℚ E] in
theorem boards1522 :
    ∃ (current : ↥d.positiveMass → Labels E L) (F : ℕ) (C₀ : ℝ),
      (∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) ∧
      0 < offset1518 d ∧ offset1518 d < span1518 d ∧ 1 ≤ C₀ ∧
      ∀ C : ℝ, C₀ ≤ C → ∀ (G : ℕ) (R : Circles (symbols1518 d) → ℝ),
        Good G (log G) (span1518 d) (degree1522 E) R →
        ∃ B : Board L E G (symbols1518 d) (degree1522 E),
          B.C = span1518 d ∧ B.R = R ∧ budget B.J B.P (degree1522 E) (symbols1518 d) = F ∧
          (∀ i s, ∀ r ∈ B.P i s, (r.leaf,r.aut) = i) ∧
          Caps B C ∧ distinct1511 B ∧
          translated1512 d B (letter1518 d) current (offset1518 d) := by
  let J : List (Pair L E) := Finset.univ.toList
  have hn : J.Nodup := Finset.nodup_toList _
  have ha : ∀ i, i ∈ J := fun i => Finset.mem_toList.mpr (Finset.mem_univ _)
  obtain ⟨current,T,hc,hθ,hC,ok,lab,blank,perm⟩ := patterns1518 d J hn ha
  let F := Erdos366.CommonCuts.budget J T (degree1522 E) (symbols1518 d)
  have c₀ := (hθ.trans hC).le
  obtain ⟨δ,hd,wide⟩ := uniform1519 T c₀ ok
  let C₀ := max 1 (max (2*(F:ℝ)) (1/δ))
  refine ⟨current,F,C₀,hc,hθ,hC,le_max_left _ _,?_⟩
  intro C big G R good
  obtain ⟨one,b⟩ := max_le_iff.mp big
  obtain ⟨price,inv⟩ := max_le_iff.mp b
  have le : 1/C ≤ δ := (div_le_iff₀ (zero_lt_one.trans_le one)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hd).mp inv)
  let B : Board L E G (symbols1518 d) (degree1522 E) :=
    ⟨J,patterns1519 G T,R,span1518 d,c₀,Fintype.card_pos,hn,ha,
      pattern1519 G T ok,blank1519 G T blank,good,Fintype.equivFin _⟩
  have eq : budget B.J B.P (degree1522 E) (symbols1518 d) = F := budget1519 G T J _
  have mapped (s : Fin (symbols1518 d+1)) : (original1511 B s).Perm
      (list1502 G (exp (offset1518 d)) (exp_pos _) (bands1518 d current s)) := by
    have hi := (perm s).map (stamp1519 G)
    rw [List.map_flatMap,reheight1522] at hi
    exact hi
  refine ⟨B,rfl,rfl,eq,labels1519 G T lab,?_,?_,?_⟩
  · have : Nonempty L := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) d.twoLeaves)
    apply caps1521 B C
    · rw [eq]
      exact price
    · intro i s r hr
      exact ⟨heights1519 G T i s r hr,le.trans ((wide G i).1 s r hr)⟩
    · intro i p hp
      exact le.trans ((wide G i).2 (cumulative B.P B.R i) _ _ B.he
        (Erdos366.GroupOrder.first B.good B.blank i)
        (increment B.good B.hc B.ok B.he i) _ le_rfl p hp)
  · intro s
    exact (mapped s).nodup_iff.mpr ((bands1518 d current s).nodup_toList.map (inject1517 _ _ _))
  · intro c
    rw [← lookup1518 d current c]
    exact mapped _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.degree1522
#print axioms Erdos366.Skeleton.Neutral.reheight1522
#print axioms Erdos366.Skeleton.Neutral.boards1522
