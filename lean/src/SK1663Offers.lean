import SK1663Credit
import SK1663Last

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


open Erdos366.BatchGate Erdos366.RingGate
open Finset
omit [IsGalois ℚ E]
variable {N : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def sweepList1663 (v : FinPlace E) (M : Matrix (Fin N) (Letters X Y) (𝓞 E))
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (U : Matrix (Fin N) (Extra X) (𝓞 E))
    (H : ℝ) (h : Fin N → ℝ) (j : Fin N)
    (b : Module.Basis (Fin N) (rf186 v) (Fin N → rf186 v)) (w : Fin N → ℝ)
    (ord : (Tail X Y ⊕ Extra X) ≃ Fin (Fintype.card (Tail X Y ⊕ Extra X)))
    (f : (Tail X Y ⊕ Extra X) → ℝ) : Prop :=
  let A := appendCols ((R*M).submatrix id (Sum.inr : Tail X Y → Letters X Y)) U
  let r := Matrix.of fun i a => ∑ k, b i k * residueMap v (A k a)
  let gain := fun i => (w i - h i)/2
  (∃ last c, supply1663 r gain ord last c ∧ f = credit1663 gain last ∧
    ∀ i, f (last i) = gain i.val) ∧
  (∀ G : ℕ, ∀ a, 0 ≤ f a / (G:ℝ)^2 ∧ f a / (G:ℝ)^2 ≤ H / (2 * (G:ℝ)^2)) ∧
  (∑ a, f a) = (H - h j)/2

theorem offers1663 {v : FinPlace E} {M : Matrix (Fin N) (Letters X Y) (𝓞 E)}
    {R : Matrix (Fin N) (Fin N) (𝓞 E)} {U : Matrix (Fin N) (Extra X) (𝓞 E)}
    {H : ℝ} {h : Fin N → ℝ} {j : Fin N}
    {b : Module.Basis (Fin N) (rf186 v) (Fin N → rf186 v)} {w : Fin N → ℝ}
    (hw : attached1653 v M R U H h j b w)
    (ord : (Tail X Y ⊕ Extra X) ≃ Fin (Fintype.card (Tail X Y ⊕ Extra X))) :
    ∃ f, sweepList1663 v M R U H h j b w ord f := by
  let A := appendCols ((R*M).submatrix id (Sum.inr : Tail X Y → Letters X Y)) U
  let r := Matrix.of fun i a => ∑ k, b i k * residueMap v (A k a)
  let gain := fun i => (w i - h i)/2
  obtain ⟨last,c,hs⟩ := last1663 r gain ord hw.2.2.2
  have hH : 0 ≤ H := by
    have hb := (hw.1 j).2.2.2.2.2
    linarith only [hb.1,hb.2]
  refine ⟨credit1663 gain last,⟨last,c,hs,rfl,pivotCredit1663 gain last hs.1⟩,?_,?_⟩
  · exact fun G a => rangeCredit1663 gain last hs.1 hH (fun i => (hw.1 i).2.2.2.2.2.2) a G
  · rw [totalCredit1663]
    have he : univ.filter (fun i => 0 < gain i) = univ.filter (fun i => h i < w i) := by
      ext i
      simp [gain,div_pos_iff_of_pos_right (show (0:ℝ) < 2 by norm_num)]
    rw [he]
    exact hw.2.2.1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sweepList1663
#print axioms Erdos366.Skeleton.Neutral.offers1663
