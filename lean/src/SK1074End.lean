import SK1070End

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


open Erdos366.Chain
variable {H D : Type} [Fintype D] [DecidableEq D] {N : ℕ} (W : Plan692 H D N)
set_option maxHeartbeats 900000
set_option maxRecDepth 30000

abbrev Edge1074 (D : Type) (N : ℕ) := D ⊕ (Fin N × D)

def align1074 : H ≃ Edge1074 D N :=
  (Equiv.ofBijective _ W.labels).symm.trans
    (Equiv.sumCongr (Equiv.refl D) (Equiv.prodCongr (finCongr W.len) (Equiv.refl D)))

theorem root1074 (i : D) : align1074 W (W.e i) = Sum.inl i := by
  change align1074 W ((Equiv.ofBijective _ W.labels) (.inl i)) = _
  simp [align1074]

theorem next1074 (j : Fin W.bs.length) (i : D) :
    align1074 W ((W.bs.get j).e i) = Sum.inr (Fin.cast W.len j,i) := by
  change align1074 W ((Equiv.ofBijective _ W.labels) (.inr (j,i))) = _
  simp [align1074,finCongr]

def base1074 (freq : ℕ → D → ℝ) (t S : ℝ) : Edge1074 D N → ℝ
  | .inl i => (S^2 - t)*freq 0 i
  | .inr (j,i) => S*freq (j.val+1) i

theorem alignPrice1074 (freq : ℕ → D → ℝ) (κ t S : ℝ) (h : H) :
    let l := fun k : Fin (W.bs.length+1) => freq k.val
    let δ := fun (k : Fin (W.bs.length+1)) i => κ * track691 W.bs W.e W.ρ i k
    let w := coeff962 l δ (drop967 t S (S^2))
    labeled1052 W.labels w h = base1074 freq t S (align1074 W h) + κ * W.ρ h := by
  intro l δ w
  obtain ⟨a,rfl⟩ := W.labels.surjective h
  rcases a with i | ⟨j,i⟩
  · change labeled1052 W.labels w (W.e i) = _ + _
    rw [first1052]
    simp [w,coeff962,first967,l,δ,track691,Erdos366.Affine.label,root1074,base1074]
  · change labeled1052 W.labels w ((W.bs.get j).e i) =
      base1074 freq t S (align1074 W ((W.bs.get j).e i)) + κ * W.ρ ((W.bs.get j).e i)
    rw [successor1052,next1074]
    simp [w,coeff962,step967,l,δ,track691,base1074]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Edge1074
#print axioms Erdos366.Skeleton.Neutral.align1074
#print axioms Erdos366.Skeleton.Neutral.root1074
#print axioms Erdos366.Skeleton.Neutral.next1074
#print axioms Erdos366.Skeleton.Neutral.base1074
#print axioms Erdos366.Skeleton.Neutral.alignPrice1074
