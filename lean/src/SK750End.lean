import SK749End
import SK748End
import SK747End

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


open Matrix Finset Erdos366.Chain Erdos366.Noise Erdos366.A6 Sensor WindowPrice PowerPrice
variable {I D : Type} [LinearOrder D] [Fintype D] {bs : List (Link I D)}
    {K X J : Type} [Field K] {A : Env X} {ρ : I → ℝ} {e : D → I}
    (P : Mux K A J D bs.length) (φ : K →+* ℂ) (α : ℝ) (μ : ℕ → D → ℂ)
    (s : Fin bs.length → Bands D) (a : Fin bs.length → ℝ)
    [Fintype X] [Fintype J]
set_option maxHeartbeats 3700000
set_option maxRecDepth 24000
local notation "p₀" => (fun k : D => mass745 P k (List.length bs))
local notation "C₀" => center692 P α

theorem numerical750 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (z : Fin bs.length → (J → X) → ℂ)
    (hG : ∀ j, (bs.get j).G.trace.re ≤ (s j).cap)
    (hq : ∀ j (c : ℂ), (star ((s j).x c) ⬝ᵥ (bs.get j).G *ᵥ (s j).x c -
      (s j).x c ⬝ᵥ (bs.get j).K *ᵥ (s j).x c).re = (s j).r * ‖c‖^2)
    (hz : ∀ j (u : J → X) i, φ ((P.win i).x (u (P.page i j)) : K) - μ j.rev.val i =
      (s j).x (z j u) i)
    (hx : ∀ i, ρ (e i) = C₀ i + Real.log (inlet (tail p₀) bs i i).re)
    (hy : ∀ (j : Fin bs.length) i, ρ ((bs.get j).e i) =
      Real.log ((bs.get j).U i i).re + Real.log (inlet (tail p₀) (bs.drop (j.val+1)) i i).re)
    (h₀ : ∀ (j : Fin bs.length) i, mass745 P i j.val = a j * (s j).p i)
    (h₁ : ∀ (j : Fin bs.length) i, mass745 P i (j.val+1) = a j * (s j).q i)
    (h : ∀ j, ∃ L₀ U : Matrix D D ℝ, (bs.get j).L = lift648 L₀ ∧ (bs.get j).U = lift648 U ∧
      (s j).cost L₀ U = (s j).P0) :
    price668 P hb φ p₀ μ / 2 - debit691 P (track691 bs e ρ) + (∑ i, P.weight i * lossRate α) ≤
      (∑ i, P.weight i * (Real.log (P.weight i) - Real.eulerMascheroniConstant)/2) +
      (∑ i, p₀ i * (1 - Real.log (p₀ i))/2) + (∑ i, P.weight i) * Real.exp (-2*α)/2 +
      ∑ j, (((s j).r * rmean (fun u => ‖z j u‖^2) + (s j).cap)/2 - a j * (s j).P0) := by
  have hA := signal747 P φ μ hb p₀ s z hG hq hz
  have hB := debit748 P C₀ (tail p₀) s a hx hy h₀ h₁ h
  rw [hB,Finset.sum_sub_distrib,← boundary749 P α]
  linarith only [hA]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.numerical750
