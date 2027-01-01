import SK969End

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


open Real Sensor Profile Finset Asymptotic
variable {N : ℕ} {θ S F B H : ℝ}
set_option maxHeartbeats 7000000
set_option maxRecDepth 33000
variable {D : Type} [Fintype D] (l : Fin (N+1) → D → ℝ) {R r₀ C : ℝ}

def reserve977 (α R r₀ : ℝ) (m : ℕ) := α + R * m / r₀
def width977 (α R r₀ : ℝ) (m : ℕ) := reserve977 α R r₀ m + α + (R+α)/r₀

theorem margins977 {α : ℝ} (ha : 0 ≤ α) (hr : 0 < R) (h₀ : 0 < r₀) (m : ℕ) :
    let F := reserve977 α R r₀ m
    let B := width977 α R r₀ m
    0 ≤ F ∧ F+α ≤ B ∧ R*m/r₀ ≤ B ∧ R ≤ B*r₀ ∧ α ≤ B*r₀ := by
  intro F B
  have hf : 0 ≤ F := by unfold F reserve977; positivity
  have hh : F+α ≤ B := le_add_of_nonneg_right (by positivity)
  have he : (R+α)/r₀ ≤ B := le_add_of_nonneg_left (add_nonneg hf ha)
  have ht := (div_le_iff₀ h₀).mp he
  refine ⟨hf,hh,?_,by linarith only [ha,ht],by linarith only [hr,ht]⟩
  have hs : R*m/r₀ ≤ F := le_add_of_nonneg_left ha
  exact hs.trans ((le_add_of_nonneg_right ha).trans hh)

theorem level977 {α : ℝ} (k : Fin N) (m : ℕ) :
    bed967 θ S (reserve977 α R r₀ m) k.castSucc + R*m/r₀ =
      clock967 θ S k.castSucc - α := by
  have hk : k.castSucc ≠ Fin.last N := by
    intro e
    have he := congrArg Fin.val e
    rw [Fin.val_castSucc,Fin.val_last] at he
    exact k.isLt.ne he
  rw [bed967,ite_eq_right hk,reserve977]
  ring

theorem error977 (α c : ℝ) (hc : 0 < c) :
    ∀ᶠ S : ℝ in atTop, 0 < c*S ∧
      ∀ k : Fin N, ∀ i (h t : ℝ), |h-t| ≤ α → 0 ≤ l k.succ i →
        (h-(t-α))*l k.succ i ≤ c*S := by
  have hx : ∀ᶠ S : ℝ in atTop, ∀ k : Fin N, ∀ i, (2*α)*l k.succ i ≤ c*S := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop ((2*α)*l k.succ i/c)] with S e
    exact (div_le_iff₀' hc).mp e
  filter_upwards [hx,eventually_gt_atTop (0:ℝ)] with S e hs
  refine ⟨mul_pos hc hs,?_⟩
  intro k i h t hh hi
  exact (mul_le_mul_of_nonneg_right
    (show h-(t-α) ≤ 2*α by linarith only [(abs_le.mp hh).2]) hi).trans (e k i)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reserve977
#print axioms Erdos366.Skeleton.Neutral.width977
#print axioms Erdos366.Skeleton.Neutral.margins977
#print axioms Erdos366.Skeleton.Neutral.level977
#print axioms Erdos366.Skeleton.Neutral.error977
