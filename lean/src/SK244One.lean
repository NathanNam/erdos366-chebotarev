import SK226End
import SK227End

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


open PowerPrice Finset
attribute [local instance] Cone.costs

variable {K X J D : Type} [Field K] [NumberField K] {A : Env X}
  (P : WindowPrice.Mux K A J D 1) (τ : AlgebraicClosure K →+* ℂ)
  (b : ℝ) (i : D) (V : P.Term i → ℂ) (x : P.Assign b)

local notation "ι₀" => algebraMap K (AlgebraicClosure K)

/-- Each amplitude already incorporates the chosen radius, phase and
sensor normalization, before the independent sign change. -/
def wire244 (k : P.Term i) : ℂ :=
  V k * τ (P.coefficient ι₀ true b i k x)

theorem signal244 :
    wire244 P τ b i V x (0, none) =
      V (0, none) * τ (ι₀ ((P.win i).x (x.1 (P.page i 0)) : K)) := by
  change V (0, none) * τ (ι₀ (P.carrier true i (Fin.castSucc 0) x.1 : K)) = _
  simp only [WindowPrice.Mux.carrier, ↓reduceIte, Fin.lastCases_castSucc]

theorem terminal244 : wire244 P τ b i V x (1, none) = 0 := by
  change V (1, none) * τ (ι₀ (P.carrier true i (Fin.last 1) x.1 : K)) = _
  simp only [WindowPrice.Mux.carrier, ↓reduceIte, Fin.lastCases_last]
  simp

theorem noiseWire244 (hd : (P.win i).d = 1) (j : Fin 2) (a : P.Piece i) :
    ‖wire244 P τ b i V x (j, some a)‖ ^ 2 = ‖V (j, some a)‖ ^ 2 := by
  simp [wire244, WindowPrice.Mux.coefficient, hd]

/-- The single live signal, its one full-sector noise, and the terminal
noise account for the entire energy, at every assignment and embedding. -/
theorem diagonal244 {u w : ℝ} (hd : (P.win i).d = 1)
    (hp : Fintype.card (P.Piece i) = 1)
    (h0 : ‖V (0, none)‖^2 = u) (ha : ∀ a, ‖V (0, some a)‖^2 = u)
    (hb : ∀ a, ‖V (1, some a)‖^2 = w) :
    (∑ k, ‖wire244 P τ b i V x k‖^2) =
      u * (‖τ (ι₀ ((P.win i).x (x.1 (P.page i 0)) : K))‖^2 + 1) + w := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_option,
    Fintype.sum_option, signal244, terminal244, norm_mul, mul_pow, h0]
  simp only [noiseWire244 P τ b i V x hd, ha, hb, sum_const, card_univ, hp,
    one_smul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.wire244
#print axioms Erdos366.Skeleton.Neutral.signal244
#print axioms Erdos366.Skeleton.Neutral.terminal244
#print axioms Erdos366.Skeleton.Neutral.noiseWire244
#print axioms Erdos366.Skeleton.Neutral.diagonal244
