import SK1158End
import A57Ball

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


open Gauss Erdos366.Affine
open OAI.NumberTheory.ExtendedRiemannHypothesis
set_option maxHeartbeats 2400000
set_option maxRecDepth 65000

variable {Λ K F J : Type} [Field K] [NumberField K] [Field F] {ι : K →+* F}
    (S₀ : Gauss.System ι)
    {I D : Λ → Type} {N : Λ → ℕ} [Finite Λ] [Finite J]
    [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (W : ∀ a, Plan692 (I a) (D a) (N a))
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ) (S : ℝ) (b : ℕ)
    (ε κ M : ℝ) (y s pay : J → ℝ) {n : ℕ} (fee : Mark1106 D n → ℝ)

def score1167 (a : Λ) (j : I a) :=
  base1074 (freq a) (t a) S (align1074 (W a) j) + κ * (W a).ρ j

local notation "v₀" => common1076 (N:=N) freq t S b ε y fee
local notation "s₀" => change1076 (P:=Mark1106 D n) W s +
  (b:ℝ) • addFee1158 (D:=D) (N:=N) (n:=n) pay
local notation "load₀" => state1075 v₀ (s₀) κ b M

/-- The Gauss coefficients at the joint layout satisfy the affine basis
conditions before simulating any prices. The one gate is shared by all
cascades. Penalties and auxiliary shifts do not move the edge variables. -/
theorem basis1167 (a : Λ) (hb : 0 < b) (hk : 0 ≤ κ) (hM : 0 ≤ M)
    (hw : ∀ j, κ*M ≤ score1167 W freq t S κ a j)
    (hg : ∀ i k, (W a).l k < (W a).l i →
      κ*M ≤ score1167 W freq t S κ a ((W a).e i) - score1167 W freq t S κ a ((W a).e k)) :
    let z := S₀.arena.x load₀
    Erdos366.Affine.Basis S₀.cold.lab.int S₀.arena.emb
      (z ∘ some ∘ place1076 a ∘ align1074 (W a)) (z none) (W a).e (W a).l := by
  intro z
  refine basis_of_values S₀.cold.av S₀.cold.ultra S₀.arena.emb
    (z ∘ some ∘ place1076 a ∘ align1074 (W a)) (z none) (W a).e (W a).l
    (mul_nonneg hk hM) hb ?_ ?_ ?_ hw hg
  · intro x
    rw [S₀.cold_emb]
    exact trivAV_le_one _
  · intro j
    simp only [Function.comp_apply,z,S₀.generic_cold.av_x]
    congr 1
    change -(base1074 (freq a) (t a) S (align1074 (W a) j) / b + κ / b *
      ((W a).ρ ((align1074 (W a)).symm (align1074 (W a) j)) + (b:ℝ)*0)) =
      -(score1167 W freq t S κ a j / b)
    rw [Equiv.symm_apply_apply,score1167]
    ring
  · rw [show z = S₀.arena.x load₀ from rfl,S₀.generic_cold.av_x]
    change Real.exp (-(0 + κ / (b:ℝ) * -M)) = _
    congr 1
    ring

/-- Output penalty multipliers are integral even at weight zero. The
auxiliary fee changes only the old legs of the trial. -/
theorem markers1167 (hε : 0 ≤ ε) (hf : ∀ p, 0 ≤ fee p) :
    let z := S₀.arena.x load₀
    ∀ a i j, z (some (marker1117 N n a i j)) ∈ S₀.cold.lab.int := by
  intro z a i j
  change S₀.cold.av (S₀.arena.x load₀ (some (marker1117 N n a i j))) ≤ 1
  rw [S₀.generic_cold.av_x,Real.exp_le_one_iff,neg_nonpos]
  change 0 ≤ ε * fee (⟨a,i⟩,j) + κ / (b:ℝ) * (0 + (b:ℝ)*0)
  simpa only [mul_zero,add_zero] using mul_nonneg hε (hf (⟨a,i⟩,j))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.score1167
#print axioms Erdos366.Skeleton.Neutral.basis1167
#print axioms Erdos366.Skeleton.Neutral.markers1167
