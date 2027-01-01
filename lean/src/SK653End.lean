import SK645End
import A57Labels
import J57Actual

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

open Erdos366.Change Erdos366.Noise Erdos366.Chain
variable {K : Type} {bs : List (Erdos366.Chain.Link K ι)} {e : ι → K}

def phase653 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (ω : ℂ) (p : Fin bs.length → Fin N) (j : K) : ℂ :=
  Sum.elim (fun _ => 1) (fun q : Fin bs.length × ι => ω^(p q.1).val)
    ((Equiv.ofBijective (Erdos366.Affine.label bs e) hb).symm j)

theorem at653 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (ω : ℂ) (p : Fin bs.length → Fin N) (q : ι ⊕ (Fin bs.length × ι)) :
    phase653 hb ω p (Erdos366.Affine.label bs e q) =
      Sum.elim (fun _ => 1) (fun r : Fin bs.length × ι => ω^(p r.1).val) q := by
  have he : (Equiv.ofBijective (Erdos366.Affine.label bs e) hb).symm
      (Erdos366.Affine.label bs e q) = q :=
    (Equiv.ofBijective (Erdos366.Affine.label bs e) hb).symm_apply_apply _
  rw [phase653,he]

theorem activate653 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (hw : IsPrimitiveRoot ω N) (hn : 0 < N) (p : Fin bs.length → Fin N)
    {ρ : K → ℝ} {z : K → ℂ} (hz : z ∈ torus ρ) :
    let f := phase653 hb ω p
    (∀ j, f j ^ N = 1) ∧ (∀ i, f (e i) = 1) ∧
      (∀ (i : Fin bs.length) (k : ι), f ((bs.get i).e k) = ω^(p i).val) ∧
      f * z ∈ torus ρ := by
  intro f
  have hroot (j : K) : f j ^ N = 1 := by
    obtain ⟨q,rfl⟩ := hb.surjective j
    unfold f
    rw [at653]
    cases q with
    | inl i => exact one_pow N
    | inr q =>
      change (ω^(p q.1).val)^N = 1
      rw [pow_right_comm,hw.pow_eq_one,one_pow]
  refine ⟨hroot,fun i => at653 hb ω p (.inl i),fun i k => at653 hb ω p (.inr (i,k)),?_⟩
  intro j
  have hu : ‖f j‖ = 1 := by
    obtain ⟨q,rfl⟩ := hb.surjective j
    unfold f
    rw [at653]
    cases q with
    | inl i => exact norm_one
    | inr q =>
      change ‖ω^(p q.1).val‖ = 1
      rw [norm_pow,hw.norm'_eq_one hn.ne',one_pow]
  rw [Pi.mul_apply,norm_mul,hu,one_mul,hz j]

variable [Fintype K]

omit [Fintype ι] in
theorem edge653 (ρ : K → ℝ) (e : ι → K) {f z : K → ℂ}
    {c : ℂ} (hf : ∀ k, f (e k) = c) :
    rotateRow ρ e (f*z) = c • rotateRow ρ e z := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [rotateRow,phases,Matrix.smul_apply,diagonal_apply_eq]
    change (Real.exp (ρ (e i)) : ℂ)⁻¹ * (f (e i) * z (e i)) =
        c * ((Real.exp (ρ (e i)) : ℂ)⁻¹ * z (e i))
    rw [hf]
    ring
  · simp [rotateRow,phases,h]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.phase653
#print axioms Erdos366.Skeleton.Neutral.at653
#print axioms Erdos366.Skeleton.Neutral.activate653
#print axioms Erdos366.Skeleton.Neutral.edge653
