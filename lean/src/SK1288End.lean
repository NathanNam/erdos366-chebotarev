import SK1287End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)
open Erdos366.Chain Erdos366.Head Erdos366.Sim

def effective1288 (s : Ordinary1178 Q) : ℝ :=
  if mode1178 Q s = true then mass1178 Q s else 0

def allowance1288 (b : ℕ) :=
  ∑ s, @ite ℝ (mode1178 Q s = true) (Classical.propDecidable _)
    (b * (mass1178 Q s / 2 * (1+1/(b:ℝ)^2))) 0

def fixed1288 (κ : ℝ) (b : ℕ) :=
  κ/2 * (log (Nat.card (bundle1279 Q pp P₀ U b)) / b) +
    legCost1158 κ (effective1288 Q) b

theorem components1288 (κ : ℝ) (R : Rig F (bundle1279 Q pp P₀ U b) (coords1262 Q))
    (hb : 0 < b) (hsize : b^2 ≤ Nat.card (bundle1279 Q pp P₀ U b))
    (V : View Plane (bundle1279 Q pp P₀ U b)) (hV : V.Separates) (site : Ordinary1178 Q → Plane) :
    (κ/b) * (log (Nat.card (bundle1279 Q pp P₀ U b))/2 +
      (allowance1288 Q b + log (Nat.card (raw1172 R b hb hsize V hV site).gears.idx)/2)) =
    fixed1288 Q pp P₀ U κ b := by
  have hT : log (Nat.card (raw1172 R b hb hsize V hV site).gears.idx)/2 =
      Fintype.card (Ordinary1178 Q) * log b := count1158 R b hb hsize
  have he : allowance1288 Q b =
      b * ∑ s, effective1288 Q s / 2 * (1+1/(b:ℝ)^2) := by
    rw [allowance1288,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : mode1178 Q s = true <;> simp [effective1288,hs]
  have hp : (b:ℝ) ≠ 0 := by positivity
  rw [hT,he,fixed1288,legCost1158]
  generalize (∑ s, effective1288 Q s / 2 * (1+1/(b:ℝ)^2)) = c
  field_simp

theorem costLimit1288 (κ : ℝ) :
    Tendsto (fixed1288 Q pp P₀ U κ) atTop (𝓝 (κ * ∑ s, effective1288 Q s / 2)) := by
  have h := ((negligible1287 Q pp P₀ U).const_mul (κ/2)).add (limit1158 κ (effective1288 Q))
  rw [mul_zero,zero_add] at h
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.effective1288
#print axioms Erdos366.Skeleton.Neutral.allowance1288
#print axioms Erdos366.Skeleton.Neutral.fixed1288
#print axioms Erdos366.Skeleton.Neutral.components1288
#print axioms Erdos366.Skeleton.Neutral.costLimit1288
