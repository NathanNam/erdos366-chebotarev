import SK745End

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


open Matrix Finset Erdos366.Chain Erdos366.Noise Erdos366.A6 Sensor WindowPrice
variable {I D : Type} [LinearOrder D] [Fintype D] {bs : List (Link I D)}
    {K X J : Type} [Field K] {A : Env X} {ρ : I → ℝ} {e : D → I}
    (P : Mux K A J D bs.length) (C : D → ℝ) (T : Matrix D D ℂ)
    (s : Fin bs.length → Bands D) (a : Fin bs.length → ℝ)
set_option maxHeartbeats 2300000
set_option maxRecDepth 19000

theorem pivot748 (j : Fin bs.length)
    (hp : ∀ i, mass745 P i j.val = a j * (s j).p i)
    (hq : ∀ i, mass745 P i (j.val+1) = a j * (s j).q i)
    (h : ∃ L₀ U : Matrix D D ℝ, (bs.get j).L = lift648 L₀ ∧ (bs.get j).U = lift648 U ∧
      (s j).cost L₀ U = (s j).P0) :
    (∑ i, (mass745 P i j.val * Real.log ((bs.get j).L i i).re +
      mass745 P i (j.val+1) * Real.log ((bs.get j).U i i).re)) = a j * (s j).P0 := by
  obtain ⟨L₀,U,hL,hU,hc⟩ := h
  rw [hL,hU,← hc,Bands.cost,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp,hq,mul_add,← mul_assoc,← mul_assoc]
  rfl

theorem debit748
    (hx : ∀ i, ρ (e i) = C i + Real.log (inlet T bs i i).re)
    (hy : ∀ (j : Fin bs.length) i, ρ ((bs.get j).e i) =
      Real.log ((bs.get j).U i i).re + Real.log (inlet T (bs.drop (j.val+1)) i i).re)
    (hp : ∀ (j : Fin bs.length) i, mass745 P i j.val = a j * (s j).p i)
    (hq : ∀ (j : Fin bs.length) i, mass745 P i (j.val+1) = a j * (s j).q i)
    (h : ∀ j, ∃ L₀ U : Matrix D D ℝ, (bs.get j).L = lift648 L₀ ∧ (bs.get j).U = lift648 U ∧
      (s j).cost L₀ U = (s j).P0) :
    debit691 P (track691 bs e ρ) = (∑ i, P.weight i * C i) +
      (∑ i, mass745 P i bs.length * Real.log (T i i).re) +
      ∑ j, a j * (s j).P0 := by
  rw [total745 P C T hx hy]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => pivot748 P s a j (hp j) (hq j) (h j))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pivot748
#print axioms Erdos366.Skeleton.Neutral.debit748
