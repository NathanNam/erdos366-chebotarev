import SK648End
import N57Family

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


open Matrix Erdos366.A6
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [LinearOrder ι] [Fintype ι]
local notation "ℳ" => Matrix ι ι ℝ
local notation "ℭ" => Matrix ι ι ℂ
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Erdos366.Change Erdos366.Noise

theorem dot649 (A : ℳ) (u v : ι → ℂ) :
    u ⬝ᵥ (lift648 A) *ᵥ v = ∑ i, ∑ j, u i * (A i j : ℂ) * v j := by
  rw [trace_expand]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (A i j : ℂ) * (u i * v j) = _
  ring

theorem trace649 (A : ℳ) : (lift648 A).trace.re = A.trace := by
  change (∑ i, (A i i : ℂ)).re = ∑ i, A i i
  rw [Complex.re_sum]
  simp

theorem quad649 (s : Bands ι) {G₀ K : ℳ} (hq : s.quad G₀ K) (z : ℂ) :
    (star (s.x z) ⬝ᵥ lift648 G₀ *ᵥ s.x z - s.x z ⬝ᵥ lift648 K *ᵥ s.x z).re =
      s.r * ‖z‖^2 := by
  have he := congrArg Complex.re (hq z)
  rw [Complex.sub_re,Complex.ofReal_re,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re] at he
  rw [dot649,dot649,Complex.sub_re]
  exact he

def pivot649 {Z α : Type} (s : Bands ι) {G₀ K L₀ U : ℳ} (ha : s.admissible G₀ K L₀ U)
    (R : Z → ℭ) (key : ι → α) (inj : Function.Injective key) (z : ℂ) : CostNode α Z ι :=
  let f := factors648 s ha
  ⟨R,lift648 G₀,lift648 K,lift648 U,lift648 L₀,
    f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2,s.x z,key,inj⟩

theorem cost649 {Z α : Type} (s : Bands ι) {G₀ K L₀ U : ℳ} (ha : s.admissible G₀ K L₀ U)
    (hq : s.quad G₀ K) (R : Z → ℭ) (key : ι → α) (inj : Function.Injective key) (z : ℂ) :
    (Erdos366.Noise.totalCost [pivot649 s ha R key inj z]).re = s.r*‖z‖^2 + G₀.trace := by
  simp only [Erdos366.Noise.totalCost,zero_add,pivot649]
  rw [Complex.add_re,quad649 s hq,trace649]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.dot649
#print axioms Erdos366.Skeleton.Neutral.trace649
#print axioms Erdos366.Skeleton.Neutral.quad649
#print axioms Erdos366.Skeleton.Neutral.pivot649
#print axioms Erdos366.Skeleton.Neutral.cost649
