import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Finset Matrix
namespace Erdos366.A6

structure Bands (ι : Type) [LinearOrder ι] where
  a : ι → ℝ
  b : ι → ℝ
  width : ∀ i, a i < b i
  side : ∀ i, b i < 0 ∨ 0 < a i
  sep : ∀ {i j}, i < j → b i < a j

namespace Bands
variable {ι : Type} [LinearOrder ι] (s : Bands ι)
def m (i : ι) := s.b i - s.a i
def p (i : ι) := if s.b i < 0 then -s.a i else s.b i
def q (i : ι) := if s.b i < 0 then -s.b i else s.a i
def x (z : ℂ) (i : ι) : ℂ := if s.b i < 0 then star z else z
def B : Matrix ι ι ℝ := Matrix.of fun i j =>
  if i = j then s.b i else if i < j then s.m j else 0
variable [Fintype ι]
def r := ∑ i, s.m i
def F (i : ι) := s.m i *
  (∏ j ∈ univ.filter (· < i), (s.b i - s.a j) / (s.b i - s.b j)) *
  (∏ j ∈ univ.filter (i < ·), (s.b j - s.b i) / (s.a j - s.b i))
def Frev (i : ι) := s.m i *
  (∏ j ∈ univ.filter (· < i), (s.a i - s.a j) / (s.a i - s.b j)) *
  (∏ j ∈ univ.filter (i < ·), (s.b j - s.a i) / (s.a j - s.a i))
def pair (i j : ι) := ∫ u in s.a i..s.b i, ∫ v in s.a j..s.b j, (1 : ℝ) / (v-u)
def P0 := (1/2 : ℝ) * (∑ i, s.m i * Real.log (s.m i)) +
  (1/2 : ℝ) * ∑ i, ∑ j ∈ univ.filter (i < ·), s.pair i j
def cost (L U : Matrix ι ι ℝ) :=
  ∑ i, (s.p i * Real.log (L i i) + s.q i * Real.log (U i i))
def cap := ∑ i, if (univ.filter (i < ·)).Nonempty then 2 * s.F i else s.F i
def quad (G K : Matrix ι ι ℝ) := ∀ z : ℂ,
  (∑ i, ∑ j, star (s.x z i) * (G i j : ℂ) * s.x z j) -
  (((∑ i, ∑ j, s.x z i * (K i j : ℂ) * s.x z j).re : ℝ) : ℂ) =
  (s.r : ℂ) * (‖z‖ : ℂ) ^ 2
def admissible (G K L U : Matrix ι ι ℝ) : Prop :=
  G.IsSymm ∧ K.IsSymm ∧ G.PosDef ∧ (G - K * G⁻¹ * K).PosDef ∧
  G = (U⁻¹)ᵀ * U⁻¹ ∧ G - K * G⁻¹ * K = Lᵀ * L ∧
  (∀ i, 0 < U i i) ∧ (∀ i, 0 < L i i) ∧
  (∀ i j, s.q i < s.q j ∨ (s.q i = s.q j ∧ j < i) → U i j = 0) ∧
  (∀ i j, s.p j < s.p i ∨ (s.p j = s.p i ∧ i < j) → L i j = 0)

def Pivots : Prop := ∃ G K L U : Matrix ι ι ℝ,
  s.admissible G K L U ∧ s.quad G K ∧ s.cost L U = s.P0 ∧ G.trace ≤ s.cap
end Bands

def SeparatedPivots : Prop :=
  ∀ {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] (s : Bands ι), s.Pivots
end Erdos366.A6
