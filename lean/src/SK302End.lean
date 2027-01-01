import SK301End
import SK300End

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


abbrev unitSet302 {ι : Type} (u : Finset ι) := u.image (some : ι → Option ι)
theorem mem302 {ι : Type} {u : Finset ι} {z : Option ι} (hz : z ∈ unitSet302 u) :
    ∃ i ∈ u, some i = z := Finset.mem_image.mp hz
local notation "U[" b "]" => unitSet302 (noise298 P b)

/-- Inverse noise coordinates can be used in the corrections. Single
power chosen after the finite family of places and before any evaluation. -/
theorem cap302 {F : Type} [Field F] [NumberField F] (T b α ε κ A₀ : ℝ)
    (i : K →+* F) (jF : F →+* E₀) (hj : jF.comp i = ι₀)
    {Λ : Type} [Fintype Λ] [Nonempty Λ] (χ : Λ → ν[b] → F) (hχ : ∀ j, phases209 (χ j))
    (Y : Trial F ν[b] (P.Assign b)) (i₀ : ∀ s, Y.idx s)
    (hi : ∀ s x, Y.coeff s (i₀ s) x = 1)
    (hY : ∀ n : ℕ, 0 < n →
      extend197 jF (shield297 Y i₀ hi (noise298 P b) n) = trial298 P T b (some n))
    (R : InfinitePlace F → P.Assign b → Y.gears.idx → MvPolynomial (Option ν[b] ⊕ ↥U[b]) F)
    (s : InfinitePlace F → ν[b] → ℝ) (M H : InfinitePlace F → ℝ) (C : ℝ)
    (B : InfinitePlace F → Body (system196 d i ((embedding196 K).comp jF)).cold.lab (P.Assign b))
    (h₀ : ∀ v x k, (∀ a, k a = i₀ a) → R v x k = 0)
    (hs : ∀ v l, l ∈ noise298 P b → s v l = 0)
    (hc : let S := system196 d i ((embedding196 K).comp jF)
          let w := modeW291 P b true (sensorW210 P T b α ε)
          ∀ v, (⟨Y.gears.idx,Y.gears.lay,original300 Y (noise298 P b) (R v) S.arena.emb
            (S.arena.x (pad w + fun o : Option ν[b] => (κ/b) * o.elim (-M v) (s v)))⟩ :
              Fam S.cold.lab.K (P.Assign b)) ∈ (B v).lower)
    (ha : letI := Fintype.ofFinite (P.Assign b)
          ∀ (v : InfinitePlace F) (z : Option ν[b] → ℂ),
          (∀ j, ‖z j‖ = Real.exp (j.elim (-M v) (fun l => s v l - b * sensorF210 P b α l))) →
          ∃ g : Λ → P.Assign b → ℝ,
            (∀ j x, 0 ≤ g j x + C) ∧ (𝔼 j, 𝔼 x, g j x) ≤ H v ∧
            ∀ j x, (∑ᶠ k, ‖original300 Y (noise298 P b) (R v) v.embedding
              (fun o => v.embedding (lift209 (χ j) o) * z o) x k‖^2) ≤ Real.exp (2*g j x))
    (hA : (∑ v : InfinitePlace F, (Place.inf v).weight * ((κ/b)*H v +
      ((Body.view (system196 d i ((embedding196 K).comp jF)).cold.lab Y.tap + B v).cost Y.env -
        (P.rig ι₀ 1 T true b).cold U₀ (wt (P.score 1 T 0 0) b)))) ≤ A₀) :
    ∀ᶠ n : ℕ in atTop, certificate298 P d (some n) T b α ε κ A₀ := by
  let := Fintype.ofFinite (P.Assign b)
  choose r hr using fun v => clearing300 Y i₀ hi (noise298 P b) (R v) (h₀ v)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (Finset.univ.sup r)] with n hn hh
  have hu (v) : r v ≤ n := (Finset.le_sup (f:=r) (Finset.mem_univ v)).trans hh
  choose W hW harch hcold using fun v => hr v n (hu v)
  let S := system196 d i ((embedding196 K).comp jF)
  refine ⟨F,inferInstance,inferInstance,i,jF,hj,Λ,inferInstance,inferInstance,χ,hχ,
    shield297 Y i₀ hi (noise298 P b) n,hY n hn,W,s,M,H,C,B,hW,?_,?_,hA⟩
  · intro v
    refine hcold v _ S.cold S.arena.emb _ ?_ (B v) (hc v)
    intro l hl
    apply coldUnit301 P T b α ε κ (M v) (s v) (hs v) S.generic_cold l
    exact Finset.mem_image.mpr (mem302 hl)
  · intro v z hz
    obtain ⟨g,hg,hg',he⟩ := ha v z hz
    refine ⟨g,hg,hg',fun j x => le_trans (le_of_eq ?_) (he j x)⟩
    refine finsum_congr fun k => ?_
    refine congrArg (· ^ 2) (harch v v.embedding
      (fun o => v.embedding (lift209 (χ j) o) * z o) ?_ x k)
    intro l hl
    apply archUnit301 P b α (M v) (s v) (hs v) (hχ j) v.embedding hz l
    exact Finset.mem_image.mpr (mem302 hl)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unitSet302
#print axioms Erdos366.Skeleton.Neutral.mem302
#print axioms Erdos366.Skeleton.Neutral.cap302
