import SK257Slot
import SK256End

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
open scoped Matrix.Norms.L2Operator BigOperators
variable {K X J : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)

def offset257 (α q t m n y : ℝ) : ∀ i, P.Term i → ℝ :=
  let h := q+t
  let H := h + (m+n)/(2*y)
  let W := H + m + n
  let A := W/(H+m)
  let B := W/(H+n)
  let d := H*W/((H+m)*(H+n))
  shift257 P α (m*A/y^2) (n*B/y^2) (q*d) (t*d)

def samplePrice257 (q t m n y : ℝ) (φ : K →+* ℂ) (x : X) : ℝ :=
  let h := q+t
  let H := h + (m+n)/(2*y)
  let W := H + m + n
  let A := W/(H+m)
  let B := W/(H+n)
  let d := H*W/((H+m)*(H+n))
  let a := φ ((P.win 0).x x : K)
  (m+n)/2 * Real.log (1+jointConstant/y) +
    (m+n)/2 * ((‖a‖^2+1)/y^2 - 1) +
    (h+m+n)/2 - rawBetween (q,q+m) (-(t+n),-t)/2 +
    (m * Real.log A + n * Real.log B + h * Real.log d)/2

def bound257 (q t m n y : ℝ) (D : ℕ) (φ : K →+* ℂ) : ℝ :=
  let := Fintype.ofFinite (P.Assign D)
  limit254 D (fun x : P.Assign D => samplePrice257 P q t m n y φ (x.1 (P.page 0 0)))

omit [Nonempty X] [NumberField K] in
theorem invariant257 (q t m n y : ℝ) (D : ℕ)
    (τ σ : K →+* ℂ) (h : ∀ x, ‖τ x‖ = ‖σ x‖) :
    bound257 P q t m n y D τ = bound257 P q t m n y D σ := by
  simp only [bound257,samplePrice257,h]

def budget257 (T α κ q t m n y : ℝ) (D : ℕ) : ℝ :=
  let v := offset257 P α q t m n y
  let R := P.rig ι₀ 1 T true D
  (𝔼 φ : K →+* ℂ, κ / D * bound257 P q t m n y D φ) +
    (R.cold U₀ (wt (numerator256 P T κ v) D) - R.cold U₀ (wt (P.score 1 T 0 0) D))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.offset257
#print axioms Erdos366.Skeleton.Neutral.samplePrice257
#print axioms Erdos366.Skeleton.Neutral.bound257
#print axioms Erdos366.Skeleton.Neutral.invariant257
#print axioms Erdos366.Skeleton.Neutral.budget257
