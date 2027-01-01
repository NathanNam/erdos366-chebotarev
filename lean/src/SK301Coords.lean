import SK298End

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


open Gauss OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators

open PowerPrice
attribute [local instance] Cone.costs
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
  (d : PairData181)

local notation "E₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K E₀
local notation "U₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term

set_option maxHeartbeats 11000000
set_option maxRecDepth 10000


local notation "U[" b "]" => Finset.image (some : ν[b] → Option ν[b]) (noise298 P b)

theorem root301 {F ι : Type} [Field F] {χ : ι → F} (hχ : phases209 χ)
    (σ : F →+* ℂ) (j : ι) : ‖σ (χ j)‖ = 1 := by
  obtain ⟨n,hn,hh⟩ := hχ j
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
  rw [← norm_pow,← map_pow,hh,map_one,norm_one,one_pow]

omit [NumberField K] [Fintype X] [Nonempty X] [Fintype J] in
theorem archUnit301 {F : Type} [Field F]
    (b α M : ℝ) (s : ν[b] → ℝ) (hs : ∀ i ∈ noise298 P b, s i = 0)
    {χ : ν[b] → F} (hχ : phases209 χ) (σ : F →+* ℂ)
    {z : Option ν[b] → ℂ}
    (hz : ∀ j, ‖z j‖ = Real.exp (j.elim (-M) (fun l => s l - b * sensorF210 P b α l))) :
    ∀ j ∈ U[b], ‖σ (lift209 χ j) * z j‖ = 1 := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  rw [norm_mul,root301 (phasesLift209 hχ),hz,one_mul]
  have ht := hs i hi
  obtain ⟨⟨r,k,l⟩,_,rfl⟩ := Finset.mem_image.mp hi
  simp [ht,sensorF210,PowerPrice.extend]

omit [NumberField K] [Fintype X] [Nonempty X] [Fintype J] in
theorem coldUnit301 {F B : Type} [Field F] [Field B]
    (T b α ε κ M : ℝ) (s : ν[b] → ℝ) (hs : ∀ i ∈ noise298 P b, s i = 0)
    {a : Arena F B} {p : PriceAt B} (ha : a.Generic p) :
    ∀ j ∈ U[b], p.av (a.x (pad (modeW291 P b true (sensorW210 P T b α ε)) +
      fun o : Option ν[b] => (κ/b) * o.elim (-M) s) j) = 1 := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  rw [ha.av_x]
  change Real.exp (-(modeW291 P b true (sensorW210 P T b α ε) i + κ/b * s i)) = 1
  rw [quiet298 P T b α ε i hi,hs i hi,mul_zero,zero_add,neg_zero,Real.exp_zero]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.root301
#print axioms Erdos366.Skeleton.Neutral.archUnit301
#print axioms Erdos366.Skeleton.Neutral.coldUnit301
