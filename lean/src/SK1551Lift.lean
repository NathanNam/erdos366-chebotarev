import SK1551Current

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
set_option maxHeartbeats 5600000
set_option maxRecDepth 18000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
   (q : Array1497Wide d p₀ t W) (i : Move1493Wide d G cap)
   (z : Fin q.p.A × Fin (Count d))

variable (r : Fin (G-1)) (l : Fin (Count d))

def replace1551 : Fin q.p.A × Fin (Count d) :=
  (q.word.symm (Function.update (q.word z.1) r (reserveOrder187 d l)),z.2)

omit [IsGalois ℚ E] in
theorem decreasing1551 (hl : l < (rank1543 d p₀ t q z).1 r) :
    rank1543 d p₀ t q (replace1551 d p₀ t q z r l) < rank1543 d p₀ t q z := by
  have key (s : Fin (G-1)) :
      (rank1543 d p₀ t q (replace1551 d p₀ t q z r l)).1 s =
        if s = r then l else (rank1543 d p₀ t q z).1 s := by
    by_cases h : s = r <;> simp [rank1543,replace1551,h]
  constructor
  · refine ⟨fun s => ?_,le_rfl⟩
    rw [key]
    split
    · subst s; exact hl.le
    · exact le_rfl
  · intro h
    have bad := h.1 r
    rw [key,ite_eq_left rfl] at bad
    exact hl.not_ge bad

omit [IsGalois ℚ E] in
theorem factor1551
    (hm : ∀ x y, q.p.mix x y = ∏ b, grid1498Wide d t b (q.word x b) (q.word y b))
    (m : Move1493Wide d G cap) (hr : t.reverse[r.val]? = some m)
    (x : Fin q.p.A × Alphabet d) :
    ∃ K : 𝓞 E,
      coefficient1551 d p₀ t q i z x = m.M ((rank1543 d p₀ t q z).1 r) (q.word x.1 r) * K ∧
      ∀ l, coefficient1551 d p₀ t q i (replace1551 d p₀ t q z r l) x =
        m.M l (q.word x.1 r) * K := by
  let F := fun y s => grid1498Wide d t s (q.word y s) (q.word x.1 s)
  have hf (y : Fin q.p.A) :
      coefficient1551 d p₀ t q i (y,z.2) x = F y r *
        ((∏ s ∈ univ.erase r, F y s) * i.M z.2 x.2) := by
    change q.p.mix y x.1 * _ = _
    rw [hm,← mul_assoc,mul_prod_erase _ _ (mem_univ r)]
  have he : grid1498Wide d t r = reorder1498 d m.M := by
    simp [grid1498Wide,past1497,hr]
  refine ⟨(∏ s ∈ univ.erase r, F z.1 s) * i.M z.2 x.2,?_,?_⟩
  · refine (hf z.1).trans ?_
    dsimp only [F]
    rw [he]
    rfl
  · intro l
    let y := q.word.symm (Function.update (q.word z.1) r (reserveOrder187 d l))
    have heq : (∏ s ∈ univ.erase r, F y s) = ∏ s ∈ univ.erase r, F z.1 s := by
      refine prod_congr rfl fun s hs => ?_
      simp [F,y,(mem_erase.mp hs).1]
    refine (hf y).trans ?_
    rw [heq]
    have h0 : F y r = m.M l (q.word x.1 r) := by
      simp [F,he,y,reorder1498]
    rw [h0]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.replace1551
#print axioms Erdos366.Skeleton.Neutral.decreasing1551
#print axioms Erdos366.Skeleton.Neutral.factor1551
