import SK807End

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


open Matrix Finset Real Erdos366.Chain Erdos366.Noise Sensor WindowPrice PowerPrice
variable {I D X J K : Type} [Fintype D] [DecidableEq D] [Field K]
    {bs : List (Link I D)} {e : D → I} {ρ : I → ℝ} {A : Env X}
    {N : ℕ} (P : Mux K A J D N) (α : ℝ) [Fintype X] [Fintype J]
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000

def entry811 (φ : K →+* ℂ) (μ : ℕ → D → ℂ)
    (b : Fin N → Link I D) (j : Fin N) :=
  tax807 (fun i => P.weight i * ratio (P.base i)^j.val)
    (fun i => P.weight i * ratio (P.base i)^(j.val+1)) (b j) +
    charge746 (b j) (fun u : J → X => fun i =>
      φ ((P.win i).x (u (P.page i j)) : K) - μ j.rev.val i)

theorem bill811 (φ : K →+* ℂ) (μ : ℕ → D → ℂ) (b : Fin N → Link I D)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (hn : bs.length = N) (hget : ∀ j : Fin bs.length, bs.get j = b (Fin.cast hn j))
    (hx : ∀ i, ρ (e i) = center692 P α i + log (inlet (tail (endMass753 P)) bs i i).re)
    (hy : ∀ (j : Fin bs.length) i, ρ ((bs.get j).e i) = log ((bs.get j).U i i).re +
        log (inlet (tail (endMass753 P)) (bs.drop (j.val+1)) i i).re) :
    let Q : Mux K A J D bs.length := hn.symm ▸ P
    price668 Q hb φ (endMass753 P) μ / 2 - debit691 Q (track691 bs e ρ) +
      (∑ i, P.weight i * lossRate α) =
      (∑ i, endMass753 P i) * (1-eulerMascheroniConstant)/2 +
      (∑ i, P.weight i)*exp (-2*α)/2 + ∑ j, entry811 P φ μ b j := by
  subst N
  have h' (j : Fin bs.length) : bs.get j = b j := hget j
  refine (exact807 P α φ μ hb hx hy).trans ?_
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  rw [h',entry811]
  refine congrArg (_ + ·) (congrArg (charge746 (b j)) ?_)
  funext u i
  rw [Pi.sub_apply,signals664,dite_eq_left j.rev.isLt]
  change φ ((P.win i).x (u (P.page i j.rev.rev)) : K) - μ j.rev.val i = _
  rw [Fin.rev_rev]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.entry811
#print axioms Erdos366.Skeleton.Neutral.bill811
