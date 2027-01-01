import SK1476End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {N M : ℕ} {Y Z : ℝ}

def terms1477 (N : ℕ) (Y : ℝ) : Set ℝ :=
  {r | ∃ (M : ℕ) (Z : ℝ), 0 < M ∧ 0 < Z ∧ r = slack1466 M N Z (Y^2)}

def optimum1477 (N : ℕ) (Y : ℝ) := sInf (terms1477 N Y)

theorem floor1477 (N : ℕ) (Y : ℝ) (hm : 0 < M) (hz : 0 < Z) :
    log (1 + Y^2) ≤ slack1466 M N Z (Y^2) := by
  have h₁ : 0 < 1 + Y^2 := by positivity
  have h₂ := pow_pos hz 2
  have hl := log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [log_div h₁.ne' h₂.ne'] at hl
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hm)
  have hv : 1 + Y^2 ≤ 1 + Y^2 +
      (((N-1)/M : ℕ):ℝ) * (sqrt (2*Z^2+(((N-1)/M : ℕ):ℝ)^2)+(((N-1)/M : ℕ):ℝ)) :=
    le_add_of_nonneg_right (by positivity)
  simp only [slack1466,log_mul (zero_lt_one.trans_le hm').ne' h₂.ne']
  linarith only [hl,log_nonneg hm',div_le_div_of_nonneg_right hv h₂.le]

theorem exists1477 (N : ℕ) (Y : ℝ) : (terms1477 N Y).Nonempty :=
  ⟨_,1,1,one_pos,one_pos,rfl⟩

theorem bounds1477 (N : ℕ) (Y : ℝ) (hm : 0 < M) (hz : 0 < Z) :
    log (1+Y^2) ≤ optimum1477 N Y ∧ optimum1477 N Y ≤ slack1466 M N Z (Y^2) := by
  have hl : ∀ r ∈ terms1477 N Y, log (1+Y^2) ≤ r := by
    rintro r ⟨m,z,hm',hz',rfl⟩
    exact floor1477 N Y hm' hz'
  exact ⟨le_csInf (exists1477 N Y) hl,csInf_le ⟨_,hl⟩ ⟨M,Z,hm,hz,rfl⟩⟩

theorem near1477 (N : ℕ) (Y : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℕ) (z : ℝ), 0 < m ∧ 0 < z ∧
      slack1466 m N z (Y^2) < optimum1477 N Y + ε := by
  obtain ⟨_,⟨m,z,hm,hz,rfl⟩,h⟩ := exists_lt_of_csInf_lt (exists1477 N Y)
    (lt_add_of_pos_right (optimum1477 N Y) he)
  exact ⟨m,z,hm,hz,h⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.terms1477
#print axioms Erdos366.Skeleton.Neutral.optimum1477
#print axioms Erdos366.Skeleton.Neutral.floor1477
#print axioms Erdos366.Skeleton.Neutral.exists1477
#print axioms Erdos366.Skeleton.Neutral.bounds1477
#print axioms Erdos366.Skeleton.Neutral.near1477
