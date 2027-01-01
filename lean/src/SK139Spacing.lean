import A6

/- Spectral 5.13, 5595–5603.  The existing Bands type at 5.11
   excludes touching intervals. Keep its formulas, remove strict
   separation, and use the same index order to break ties. -/
noncomputable section
open Finset Matrix
namespace Erdos366.Register.Spacing
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure Data (k : ℕ) where
  a : Fin k → ℝ
  b : Fin k → ℝ
  width : ∀ i, a i < b i
  side : ∀ i, b i < 0 ∨ 0 < a i
  ordered : ∀ i j : Fin k, i.val + 1 = j.val → b i ≤ a j

namespace Data
variable {k : ℕ} (s : Data k)
def m (i : Fin k) := s.b i - s.a i
def p (i : Fin k) := if s.b i < 0 then -s.a i else s.b i
def q (i : Fin k) := if s.b i < 0 then -s.b i else s.a i
def x (z : ℂ) (i : Fin k) : ℂ := if s.b i < 0 then star z else z
def r := ∑ i, s.m i
def pair (i j : Fin k) := ∫ u in s.a i..s.b i, ∫ v in s.a j..s.b j, (1 : ℝ) / (v-u)
def P0 := (1/2 : ℝ) * (∑ i, s.m i * Real.log (s.m i)) +
  (1/2 : ℝ) * ∑ i, ∑ j ∈ univ.filter (i < ·), s.pair i j
def cost (L U : Matrix (Fin k) (Fin k) ℝ) :=
  ∑ i, (s.p i * Real.log (L i i) + s.q i * Real.log (U i i))
def quad (G K : Matrix (Fin k) (Fin k) ℝ) := ∀ z : ℂ,
  (∑ i, ∑ j, star (s.x z i) * (G i j : ℂ) * s.x z j) -
  (((∑ i, ∑ j, s.x z i * (K i j : ℂ) * s.x z j).re : ℝ) : ℂ) =
  (s.r : ℂ) * (‖z‖ : ℂ) ^ 2
def admissible (G K L U : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  G.IsSymm ∧ K.IsSymm ∧ G.PosDef ∧ (G - K * G⁻¹ * K).PosDef ∧
  G = (U⁻¹)ᵀ * U⁻¹ ∧ G - K * G⁻¹ * K = Lᵀ * L ∧
  (∀ i, 0 < U i i) ∧ (∀ i, 0 < L i i) ∧
  (∀ i j, s.q i < s.q j ∨ (s.q i = s.q j ∧ j < i) → U i j = 0) ∧
  (∀ i j, s.p j < s.p i ∨ (s.p j = s.p i ∧ i < j) → L i j = 0)

def result (Z : ℝ) : Prop :=
  let h : ℝ := (k:ℝ) - 1
  ∃ G K L U : Matrix (Fin k) (Fin k) ℝ,
    s.admissible G K L U ∧ s.quad G K ∧
    s.P0 - s.cost L U + G.trace / (2*Z^2) ≤
      s.r / (2*Z^2) * (1 + h * (Real.sqrt (2*Z^2 + h^2) + h))
end Data

/-- No strict gap. The metric may depend on Z. -/
def s5_13 : Prop := ∀ {k : ℕ}, 0 < k → ∀ s : Data k, ∀ Z : ℝ, 0 < Z → s.result Z

variable {k : ℕ} (b : Erdos366.A6.Bands (Fin k))

def forgetGap : Data k :=
  ⟨b.a,b.b,b.width,b.side,fun _ _ h => (b.sep (Fin.lt_def.mpr (by omega))).le⟩

/-- Interface identity only. 5.13 is still an open assertion. -/
theorem sameFormulas :
    (forgetGap b).admissible = b.admissible ∧ (forgetGap b).quad = b.quad ∧
    (forgetGap b).cost = b.cost ∧ (forgetGap b).P0 = b.P0 ∧ (forgetGap b).r = b.r :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Erdos366.Register.Spacing
end
