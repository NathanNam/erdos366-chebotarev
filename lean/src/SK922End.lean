import SK812End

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


open Matrix Finset Erdos366.Chain Erdos366.Noise Sensor WindowPrice
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

variable {I D : Type} [Fintype D] [DecidableEq D] {bs : List (Link I D)}
    {ρ : I → ℝ} {e : D → I}
    (p : ℕ → D → ℝ) (C : D → ℝ) (T : Matrix D D ℂ)
open Real

theorem total922
    (hx : ∀ i, ρ (e i) = C i + Real.log (inlet T bs i i).re)
    (hy : ∀ (j : Fin bs.length) i, ρ ((bs.get j).e i) =
      Real.log ((bs.get j).U i i).re + Real.log (inlet T (bs.drop (j.val+1)) i i).re) :
    (∑ i, ∑ j : Fin (bs.length+1), p j.val i * track691 bs e ρ i j) =
      (∑ i, p 0 i * C i) +
      (∑ i, p bs.length i * Real.log (T i i).re) +
      ∑ j : Fin bs.length, ∑ i,
        (p j.val i * Real.log ((bs.get j).L i i).re +
          p (j.val+1) i * Real.log ((bs.get j).U i i).re) := by
  rw [← sum_add_distrib,show
    (∑ j : Fin bs.length, ∑ i,
      (p j.val i * Real.log ((bs.get j).L i i).re +
        p (j.val+1) i * Real.log ((bs.get j).U i i).re)) = _ from sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  let L := fun j : Fin (bs.length+1) => Real.log (inlet T (bs.drop j.val) i i).re
  let U := fun j : Fin bs.length => Real.log ((bs.get j).U i i).re
  let w := fun j : Fin (bs.length+1) => p j.val i
  have h₀ : track691 bs e ρ i 0 = C i + L 0 := by
    simpa only [track691,Fin.cases_zero,L,Fin.val_zero,List.drop_zero] using hx i
  have hL (j : Fin bs.length) : L j.castSucc = Real.log ((bs.get j).L i i).re := by
    dsimp only [L,Fin.val_castSucc]
    rw [← List.cons_get_drop_succ (n:=j),inlet]
  have hf : L (Fin.last bs.length) = Real.log (T i i).re := by
    rw [show L (Fin.last bs.length) = Real.log (inlet T (bs.drop bs.length) i i).re from rfl,
      List.drop_length,inlet]
  have h := path745 w L (track691 bs e ρ i) U (C i) h₀ (fun j => hy j i)
  have hw : w 0 = p 0 i := rfl
  simp only [hL,hf,hw] at h
  exact h

omit [DecidableEq D] in
theorem split922 (N : ℕ) :
    (∑ i, head758 (p 0 i)) + (∑ i, p N i * (1-log (p N i))/2) =
      ((∑ i, p N i) * (1-eulerMascheroniConstant)/2) +
      ∑ j : Fin N, ∑ i,
        (head758 (p j.val i) - head758 (p (j.val+1) i)) := by
  rw [sum_comm,sum_mul,sum_div,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [telescoping759 (fun j => head758 (p j i))]
  simp only [head758]
  ring



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.total922
#print axioms Erdos366.Skeleton.Neutral.split922
