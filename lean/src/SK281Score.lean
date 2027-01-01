import SK280Cost
import SK258End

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


open PowerPrice
variable {K X J I : Type} [Field K] {A : Env X}
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)

/-- One shift per slot. Signal and noise receive the same shift. -/
def β281 (α κ q t m n y : ℝ) (i : Fin 2 × I) (j : Fin 2) : ℝ :=
  κ * offset280 P α q t m n y i (j,none)

theorem score281 (T α κ q t m n y : ℝ) :
    numerator280 P T κ (offset280 P α q t m n y) =
      P.score 1 T 0 (β281 P α κ q t m n y) := by
  funext i k
  have he : offset280 P α q t m n y i k =
      offset280 P α q t m n y i (k.1,none) := rfl
  simp only [numerator280, WindowPrice.Mux.score, Pi.zero_apply,
    ite_self, sub_zero, add_zero, β281]
  rw [he, add_assoc]

variable [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)

/-- The actual per-scale difference defines the difference of frozen
prices with the common slot shift and zero change of window tops. -/
theorem frozen281 (Z : Gauss.Zoom U₀) (T α κ q t m n y : ℝ) :
    (Asymptotic.mk Z.U fun j =>
      let R := P.rig ι₀ 1 T true (Z.b j)
      R.cold U₀ (wt (numerator280 P T κ (offset280 P α q t m n y)) (Z.b j)) -
        R.cold U₀ (wt (P.score 1 T 0 0) (Z.b j))) =
      P.frozen 1 0 (β281 P α κ q t m n y) true Z T - P.frozen 1 0 0 true Z T := by
  rw [score281]
  unfold WindowPrice.Mux.frozen PowerPrice.frozen
  rw [← Asymptotic.mk_sub]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.β281
#print axioms Erdos366.Skeleton.Neutral.score281
#print axioms Erdos366.Skeleton.Neutral.frozen281
