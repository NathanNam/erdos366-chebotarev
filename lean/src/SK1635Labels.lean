import SK1540End
import SK1517End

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


open Erdos366.Paths Erdos366.GroupOrder Erdos366.SingleRuns Erdos366.QuotientTerm
open Global366.GainLink.Packet
omit [IsGalois ℚ E]
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

omit [Fintype L] in
theorem recover1635 (G : ℕ) {U V : Labels E L}
    (h : (list1502 G 1 one_pos U).Perm (list1502 G 1 one_pos V)) : U = V := by
  have mem (T : Labels E L) (z : L × Gal(E/ℚ) × Band) :
      entry1502 G 1 one_pos z ∈ list1502 G 1 one_pos T ↔ z ∈ T := by
    rw [list1502,List.mem_map]
    constructor
    · rintro ⟨w,hw,eq⟩
      obtain rfl := inject1517 G 1 one_pos eq
      exact Finset.mem_toList.mp hw
    · intro hz
      exact ⟨z, Finset.mem_toList.mpr hz, rfl⟩
  exact Finset.ext fun z => (mem U z).symm.trans (h.mem_iff.trans (mem V z))

theorem initial1635 {cap : ℝ} {e : ℕ} (B : Board L E G (symbols1518 d) e)
    (t : List (Move1493Wide d G cap)) (j j' : Fin (G^2))
    (w : Fin (G-1) → Alphabet d) :
    let s := letter1518 d ∘ put1509 t.length w (reserveCol187 d)
    initial B s (picks1509Wide d t j) (t.length+1) =
      initial B s (picks1509Wide d t j') (t.length+1) := by
  intro s
  apply prefix_lists
  intro a ha
  refine ⟨rfl,?_⟩
  by_cases before : a.val < t.length
  · right
    have inside : a.val < t.reverse.length := by simpa only [List.length_reverse] using before
    simp only [picks1509Wide,List.getElem?_eq_getElem inside]
    rfl
  · left
    have here : t.length = a.val := by omega
    unfold s
    rw [Function.comp_apply,here,putHere1509]
    rfl

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)
    (r : Run1530 d sys p₀ pr cap Z C shape current G)
    (t : List (Move1493Wide d G cap)) (ht : t.length < G) (j j' : Fin (G^2))

include ht in
theorem prior1635 (a : Fin (Fintype.card (words1515 d G))) :
    r.old t j a = r.old t j' a := by
  let w := (Fintype.equivFin (words1515 d G)).symm a
  let s := letter1518 d ∘ put1509 t.length w (reserveCol187 d)
  let old := fun k => (initial r.B s (picks1509Wide d t k) (t.length+1)).map
    (Erdos366.Phases.shift r.t)
  have coded (k : Fin (G^2)) : (old k).Perm (list1502 G 1 one_pos (r.old t k a)) := by
    let p := (pre1540 d sys p₀ pr cap Z C shape current r t k).p
    have rep := r.represented t ht k (a,reserveCol187 d)
    change (old k).Perm (list1502 G p.κ₀ p.pos (∅ : Labels E L) ++
        list1502 G 1 one_pos (r.old t k a)) at rep
    have empty : list1502 G p.κ₀ p.pos (∅ : Labels E L) = [] := by simp [list1502]
    rw [empty,List.nil_append] at rep
    exact rep
  have same : old j = old j' := congrArg (List.map (Erdos366.Phases.shift r.t))
    (initial1635 d r.B t j j' w)
  exact recover1635 G ((coded j).symm.trans ((List.Perm.of_eq same).trans (coded j')))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recover1635
#print axioms Erdos366.Skeleton.Neutral.initial1635
#print axioms Erdos366.Skeleton.Neutral.prior1635
