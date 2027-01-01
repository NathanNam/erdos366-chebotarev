import SK746End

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


open Matrix Finset Erdos366.Chain Erdos366.Noise Erdos366.Head Erdos366.A6 WindowPrice
variable {I D : Type} [LinearOrder D] [Fintype D]
    {bs : List (Link I D)} {e : D → I}
    {K X J : Type} [Field K] {A : Env X} (P : Mux K A J D bs.length)
    (φ : K →+* ℂ) (μ : ℕ → D → ℂ)
set_option maxHeartbeats 2500000
set_option maxRecDepth 19000

theorem page747 (j : Fin bs.length) (u : J → X) (i : D) :
    signals664 P φ u j.rev.val i = φ ((P.win i).x (u (P.page i j)) : K) := by
  rw [signals664,dite_eq_left j.rev.isLt]
  change φ ((P.win i).x (u (P.page i j.rev.rev)) : K) = _
  rw [Fin.rev_rev]

variable [Fintype X] [Fintype J]

theorem signal747 (hb : Function.Bijective (Erdos366.Affine.label bs e)) (p : D → ℝ)
    (s : Fin bs.length → Bands D) (z : Fin bs.length → (J → X) → ℂ)
    (hG : ∀ j, (bs.get j).G.trace.re ≤ (s j).cap)
    (hq : ∀ j (a : ℂ), (star ((s j).x a) ⬝ᵥ (bs.get j).G *ᵥ (s j).x a -
      (s j).x a ⬝ᵥ (bs.get j).K *ᵥ (s j).x a).re = (s j).r * ‖a‖^2)
    (hz : ∀ j (u : J → X) i, φ ((P.win i).x (u (P.page i j)) : K) - μ j.rev.val i =
      (s j).x (z j u) i) :
    price668 P hb φ p μ / 2 ≤
      (∑ i, p i) / 2 + ∑ j, ((s j).r * rmean (fun u => ‖z j u‖^2) + (s j).cap)/2 := by
  rw [price668,cost746,add_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  have hh : (fun u => signals664 P φ u j.rev.val - μ j.rev.val) =
      (fun u => (s j).x (z j u)) := by
    funext u i
    rw [Pi.sub_apply,page747,hz]
  rw [hh]
  exact bound746 (s j) (bs.get j) (hG j) (hq j) (z j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.page747
#print axioms Erdos366.Skeleton.Neutral.signal747
