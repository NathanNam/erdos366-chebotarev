import SK1576Physical
import SK1530Run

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


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 980000
set_option maxRecDepth 15000
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)
  (r : Run1530 d sys p₀ pr cap Z C shape current G) (t : List (Move1493Wide d G cap))
  (j : Fin (G^2))

theorem raw1582 (ht : t.length + 1 = G) :
    let q := schedule1530 d sys p₀ pr cap Z C shape current r t j
    ∀ (x : Fin q.p.A × Alphabet d),
    let s := letter1518 d ∘ word1509Wide d p₀ t q x
    let u := picks1509Wide d t j
    ∀ R ∈ (initial r.B s u G).map (Erdos366.Phases.shift r.t),
      ∃ J : Band, physical1576 d R.aut q.p x.1 x.2 R.leaf J ∧
        R.lo = J.lo ∧ R.hi = J.hi := by
  intro q x s u R hR
  have rep : ((initial r.B s u (t.length+1)).map (Erdos366.Phases.shift r.t)).Perm
      (list1502 G q.p.κ₀ q.p.pos (now d q.p x.2) ++ list1502 G 1 one_pos (q.p.old x.1)) :=
    r.represented t ht.le j x
  rw [ht] at rep
  rcases List.mem_append.mp (rep.mem_iff.mp hR) with hr|hr
  · obtain ⟨⟨l,g,B⟩,hm,rfl⟩ := List.mem_map.mp hr
    exact ⟨B.scale q.p.κ₀ q.p.pos,.inl ⟨B,Finset.mem_toList.mp hm,rfl,rfl⟩,rfl,rfl⟩
  · obtain ⟨⟨l,g,B⟩,hm,rfl⟩ := List.mem_map.mp hr
    refine ⟨B,.inr (Finset.mem_toList.mp hm),?_,?_⟩
    · exact one_mul _
    · exact one_mul _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw1582
