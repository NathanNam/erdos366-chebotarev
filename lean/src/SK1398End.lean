import SK1397End
import SK919End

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


open Matrix Finset Real Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 6400000
set_option maxRecDepth 50000
variable {I D X : Type} [Fintype D] [DecidableEq D] [Fintype X]
    (w : Link I D) {s : ℝ} (hs : 0 < s)

def rekey1398 (g : D → ℝ) (hi : Function.Injective g)
    (hu : ∀ i k, w.U i k ≠ 0 → g i ≤ g k) : Link I D :=
  { w with l := g, hi := hi, hu := hu }

theorem diagonal1398 (z : ℂ) (hr : 0 < z.re) (hi : z.im = 0) (s : ℝ) (hs : 0 < s) :
    0 < ((s : ℂ) • z).re ∧ (((s : ℂ) • z).re : ℂ) = (s : ℂ) • z := by
  simp only [smul_eq_mul, Complex.re_ofReal_mul]
  refine ⟨mul_pos hs hr,?_⟩
  apply Complex.ext <;> simp [hi]

include hs in
theorem feasible1398 (l g p q : D → ℝ) (x : X → D → ℂ)
    (hi : Function.Injective g) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hl : ∀ i k, w.L i k ≠ 0 → l k ≤ l i) (hu : ∀ i k, w.U i k ≠ 0 → g i ≤ g k)
    (hd : ∀ i, 0 < (w.L i i).re ∧ (w.L i i).im = 0 ∧
      0 < (w.U i i).re ∧ (w.U i i).im = 0) :
    feasible918 w.e l g (fun i => s * p i) (fun i => s * q i) x
      (s * (charge746 w x + tax807 p q w)) := by
  let b := rekey1398 w g hi hu
  refine ⟨rescale1396 b hs,rfl,rfl,?_,?_,?_,?_⟩
  · exact fun i => diagonal1398 _ (hd i).1 (hd i).2.1 _ (Real.sqrt_pos.mpr hs)
  · intro i
    have h := diagonal1398 _ (hd i).2.2.1 (hd i).2.2.2 _ (inv_pos.mpr (Real.sqrt_pos.mpr hs))
    rw [Complex.ofReal_inv] at h
    exact h
  · intro i k h
    exact hl i k fun e => h (by simp [rescale1396,b,rekey1398,e])
  · exact (node1397 b hs p q hp hq (fun i => (hd i).1)
      (fun i => (hd i).2.2.1) x).le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rekey1398
#print axioms Erdos366.Skeleton.Neutral.diagonal1398
#print axioms Erdos366.Skeleton.Neutral.feasible1398
