import SK1567End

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal Finset
set_option maxRecDepth 12300
variable (p : Plan d G) (g : Gal(E/ℚ)) (m : Fin d.mesh.N)

omit [IsGalois ℚ E] in
theorem midpoint1580 : middle1567 d m ∈ piece1567 d m := by
  have e := (piece1567 d m).lt
  change (piece1567 d m).lo ≤ ((piece1567 d m).lo + (piece1567 d m).hi) / 2 ∧
    ((piece1567 d m).lo + (piece1567 d m).hi) / 2 < (piece1567 d m).hi
  constructor <;> linarith

omit [IsGalois ℚ E] in
theorem whole1580 (hi : currentBands d p) (i : ↥d.positiveMass) (l : L)
    (h : 0 < indicator d.marked i.val l g (middle1567 d m)) :
    ∃ J : Band, (l,g,J) ∈ p.current i ∧ J.lo ≤ (piece1567 d m).lo ∧
      (piece1567 d m).hi ≤ J.hi := by
  let A := piece1567 d m
  have hit : ∀ x ∈ A, ∃ I : Band, (l,g,I) ∈ p.current i ∧ x ∈ I := by
    intro x hx
    apply ((hi i l g).1 x (A.mem_pos hx)).mp
    have he : 0 < indicator d.marked i.val l g x := by
      rw [(d.leafStep i.val l).on_cell g m.val m.isLt _ hx,
        ← (d.leafStep i.val l).on_cell g m.val m.isLt _ (midpoint1580 d m)]
      exact h
    by_contra hn
    simp [indicator,hn] at he
  obtain ⟨I,mem,hx⟩ := hit A.lo A.lo_mem
  have p₁ := Band.mem_iff.mp hx
  refine ⟨I,mem,p₁.1,?_⟩
  by_contra! bad
  obtain ⟨J,other,hj⟩ := hit I.hi ⟨p₁.2.le,bad⟩
  have hp := Band.mem_iff.mp hj
  have ne : I ≠ J := by
    rintro rfl
    exact (lt_irrefl _) hp.2
  rcases (hi i l g).2 I J mem other ne with h₁|h₁
  · exact (not_lt.mpr hp.1) h₁
  · exact (not_lt.mpr ((I.lt.trans hp.2).le)) h₁

omit [IsGalois ℚ E] in
theorem active1580 (hi : currentBands d p) (b : Alphabet d) (j : ℕ)
    (h : active185 d g (middle1567 d m) j b) :
    ∃ w : L → ℕ, j ≤ ∑ l, w l ∧ (∀ l, w l ≤ 1) ∧ ∀ l, 0 < w l →
      ∃ J : Band, (l,g,J) ∈ now d p b ∧ J.lo ≤ (piece1567 d m).lo ∧
        (piece1567 d m).hi ≤ J.hi := by
  rcases h with ⟨i,rfl,le⟩
  refine ⟨fun l => indicator d.marked i.val l g (middle1567 d m),le,?_,?_⟩
  · intro l
    simp only [indicator]
    split <;> omega
  · exact fun l hl => whole1580 d p g m hi i l hl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.midpoint1580
#print axioms Erdos366.Skeleton.Neutral.whole1580
#print axioms Erdos366.Skeleton.Neutral.active1580
