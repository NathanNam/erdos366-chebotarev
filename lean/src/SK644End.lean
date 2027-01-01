import SK643End
import Q58Cascade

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


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

open Finset
open scoped BigOperators
variable {N : ℕ} {ω : ℂ}

variable {Z : Type} {r : ℝ} {s : Erdos366.Change.Stage ι}
  {R : Matrix ι ι ℂ}

theorem unit644 (hu : Rᴴ * R = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    (z • R)ᴴ * (z • R) = 1 := by
  have he : star z * z = 1 := by
    rw [Complex.star_def,Complex.conj_mul',hz]
    norm_num
  rw [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,smul_smul,he,one_smul,hu]

theorem node644 (D : Erdos366.Change.Node Z ι) (hs : Erdos366.Change.Good s)
    (hu : Rᴴ * R = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    let a := turned R s
    let b := Erdos366.Change.step D (turned (z • R) s)
    Erdos366.Change.Good b ∧
    Q b.X b.W = Q s.X s.W + (increment D.C (z^2 • a.X) (z • a.W) D.h).re := by
  have hh := Erdos366.Change.rotate hs.1 hs.2 (unit644 hu hz) s.W
  obtain ⟨hg,he⟩ := step_score D (s:=turned (z • R) s) ⟨hh.1,hh.2.1⟩
  refine ⟨hg,he.trans ?_⟩
  dsimp only [turned]
  rw [hh.2.2,transpose_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    smul_smul,← sq,smul_mulVec]

theorem budget644 (hw : IsPrimitiveRoot ω N) (D : Erdos366.Change.Node Z ι)
    (hs : Erdos366.Change.Good s) (hu : Rᴴ * R = 1) (hc : ‖D.C‖ ≤ r) (hr : r < 1)
    (k : ℕ) (hk : 0 < k) (hn : 2*k+2 < N) :
    (𝔼 t : Fin N, (let b := Erdos366.Change.step D (turned ((ω^t.val) • R) s); Q b.X b.W)) ≤
        (1+loss642 r k)*(Q s.X s.W + (increment D.C 0 0 D.h).re) := by
  have : NeZero N := ⟨by omega⟩
  have hx := Erdos366.Change.rotate hs.1 hs.2 hu s.W
  have hh := price643 hw hx.1 hx.2.1 hc hr (R *ᵥ s.W) D.h k hk hn
  rw [hx.2.2] at hh
  refine le_trans ?_ hh
  rw [← Fintype.expect_const (ι:=Fin N) (Q s.X s.W),← expect_add_distrib]
  exact expect_le_expect fun t _ => (node644 D hs hu (z:=ω^t.val)
    (by rw [norm_pow,hw.norm'_eq_one (by omega),one_pow])).2.le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unit644
#print axioms Erdos366.Skeleton.Neutral.node644
#print axioms Erdos366.Skeleton.Neutral.budget644
