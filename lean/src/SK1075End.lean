import SK1074End
import SK209End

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


open Gauss Erdos366.Prices.Cut
variable {H D : Type} [Fintype D] [DecidableEq D] {N : ℕ} (W : Plan692 H D N)
set_option maxHeartbeats 1100000
set_option maxRecDepth 35000

def state1075 {ν : Type} (w s : ν → ℝ) (κ b M : ℝ) :=
  pad w + fun o : Option ν => (κ/b) * o.elim (-M) s

def edge1075 {ν : Type} (m : Edge1074 D N → ν) : Option H → Option ν :=
  Option.map (m ∘ align1074 W)

theorem onDisk1075 {ν : Type} (m : Edge1074 D N → ν) (s f : ν → ℝ)
    (hs : ∀ e, s (m e) = W.ρ ((align1074 W).symm e)) (hf : ∀ e, f (m e) = 0)
    (b M : ℝ) (z : Option ν → ℂ)
    (hz : ∀ j, ‖z j‖ = Real.exp (j.elim (-M) (fun j => s j - b*f j))) :
    ‖z (edge1075 W m none)‖ = Real.exp (-M) ∧
    ∀ i, ‖z (edge1075 W m (some i))‖ = Real.exp (W.ρ i) := by
  refine ⟨hz none,fun i => ?_⟩
  rw [hz]
  simp [edge1075,hf,hs]

variable {K F : Type} [Field K] [NumberField K] [Field F] {ι : K →+* F} {S₀ : Gauss.System ι}
    (Z : Gauss.Zoom S₀)

theorem onCold1075 (freq : ℕ → D → ℝ) (t S κ M : ℝ)
    {ν : Z.I → Type} (m : ∀ j, Edge1074 D N → ν j) (w s : ∀ j, ν j → ℝ)
    (hw : ∀ j e, w j (m j e) = base1074 freq t S e / Z.b j)
    (hs : ∀ j e, s j (m j e) = W.ρ ((align1074 W).symm e)) :
    let l := fun k : Fin (W.bs.length+1) => freq k.val
    let δ := fun (k : Fin (W.bs.length+1)) i => κ * track691 W.bs W.e W.ρ i k
    let c := coeff962 l δ (drop967 t S (S^2))
    ∀ j i, state1075 (w j) (s j) κ (Z.b j) M (edge1075 W (m j) i) =
      weight1056 W.labels Z c (κ*M) j i := by
  intro l δ c j i
  cases i with
  | none =>
    change 0 + κ / (Z.b j : ℝ) * -M = -(κ*M / (Z.b j : ℝ))
    ring
  | some i =>
    change w j (m j (align1074 W i)) + κ/(Z.b j : ℝ)*s j (m j (align1074 W i)) =
      labeled1052 W.labels c i / (Z.b j : ℝ)
    have ha := alignPrice1074 W freq κ t S i
    change labeled1052 W.labels c i = _ at ha
    rw [hw,hs,Equiv.symm_apply_apply,ha]
    ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.state1075
#print axioms Erdos366.Skeleton.Neutral.edge1075
#print axioms Erdos366.Skeleton.Neutral.onDisk1075
#print axioms Erdos366.Skeleton.Neutral.onCold1075
