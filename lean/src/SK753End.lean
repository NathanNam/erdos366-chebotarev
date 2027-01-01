import SK750End
import SK751End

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
    {N : ℕ} (P : Mux K A J D N) (φ : K →+* ℂ) (α : ℝ) (μ : ℕ → D → ℂ)
    (s : Fin N → Bands D) (a : Fin N → ℝ) [Fintype X] [Nonempty X] [Fintype J]
    (f : Fin N → X → ℂ) (c : Fin N → ℂ)
set_option maxHeartbeats 3900000
set_option maxRecDepth 23000

def endMass753 (i : D) := P.weight i * ratio (P.base i)^N

def charge753 :=
    (∑ i, P.weight i * (Real.log (P.weight i) - Real.eulerMascheroniConstant)/2) +
    (∑ i, endMass753 P i * (1 - Real.log (endMass753 P i))/2) +
      ∑ j, (((s j).r * rmean (fun x => ‖f j x - c j‖^2) + (s j).cap)/2 - a j * (s j).P0)

theorem compute753 (π : Fin N → J) (b : Fin N → Link I D)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (hn : bs.length = N) (hget : ∀ j : Fin bs.length, bs.get j = b (Fin.cast hn j))
    (hG : ∀ j, (b j).G.trace.re ≤ (s j).cap)
    (hq : ∀ j (x : ℂ), (star ((s j).x x) ⬝ᵥ (b j).G *ᵥ (s j).x x -
      (s j).x x ⬝ᵥ (b j).K *ᵥ (s j).x x).re = (s j).r * ‖x‖^2)
    (hz : ∀ j (u : J → X) i, φ ((P.win i).x (u (P.page i j)) : K) - μ j.rev.val i =
      (s j).x (f j (u (π j)) - c j) i)
    (hx : ∀ i, ρ (e i) = center692 P α i + Real.log (inlet (tail (endMass753 P)) bs i i).re)
    (hy : ∀ (j : Fin bs.length) i, ρ ((bs.get j).e i) = Real.log ((bs.get j).U i i).re +
        Real.log (inlet (tail (endMass753 P)) (bs.drop (j.val+1)) i i).re)
    (h₀ : ∀ (j : Fin N) i, P.weight i * ratio (P.base i)^j.val = a j * (s j).p i)
    (h₁ : ∀ (j : Fin N) i, P.weight i * ratio (P.base i)^(j.val+1) = a j * (s j).q i)
    (h : ∀ j, ∃ L₀ U : Matrix D D ℝ, (b j).L = lift648 L₀ ∧ (b j).U = lift648 U ∧
      (s j).cost L₀ U = (s j).P0) :
    let Q : Mux K A J D bs.length := hn.symm ▸ P
    price668 Q hb φ (endMass753 P) μ / 2 - debit691 Q (track691 bs e ρ) +
      (∑ i, P.weight i * lossRate α) ≤ charge753 P s a f c +
      (∑ i, P.weight i) * Real.exp (-2*α)/2 := by
  subst N
  have h' (j : Fin bs.length) : bs.get j = b j := hget j
  have he := numerical750 P φ α μ s a hb (fun j (u : J → X) => f j (u (π j)) - c j)
    (fun j => by rw [h']; exact hG j)
    (fun j => by rw [h']; exact hq j)
    hz hx hy h₀ h₁ (fun j => by rw [h']; exact h j)
  simp only [variance751 π f] at he
  unfold charge753
  rw [add_right_comm _ _ ((∑ i, P.weight i) * Real.exp (-2*α)/2)]
  exact he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.endMass753
#print axioms Erdos366.Skeleton.Neutral.charge753
#print axioms Erdos366.Skeleton.Neutral.compute753
