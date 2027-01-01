import SK280Guards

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


open PowerPrice Erdos366.Prices.Cut
variable {K X J I : Type} [Field K] {A : Env X}
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" r "]" => Var (P.Assign r) P.Term

def numerator280 (T κ : ℝ) (v : ∀ i, P.Term i → ℝ) (i : Fin 2 × I) (j : P.Term i) :=
  P.score 1 T 0 0 i j + κ * v i j

/-- The large parameter is chosen before the seed scale. This also
pays for the negative weight of the auxiliary coordinate. -/
theorem pay280 [Fintype I] (κ M : ℝ) (v : ∀ i, P.Term i → ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ i j,
      max 0 (κ*M) < numerator280 P T κ v i j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), (P.tendsto_coeffScore one_pos i j.1).eventually
    (eventually_gt_atTop (max 0 (κ*M) - κ*v i j))] with T ht hg
  have hf := P.floorScore_pos one_pos ht i
  simp only [numerator280,WindowPrice.Mux.score,Pi.zero_apply,ite_self,sub_zero]
  linarith only [hf,hg]

theorem ready280 {T r : ℝ} (α ε κ M : ℝ) (v : ∀ i, P.Term i → ℝ)
    (hr : 0 < r) (h : ∀ i j, max 0 (κ*M) < numerator280 P T κ v i j) :
    let s := PowerPrice.extend (P.Assign r) v 0
    let w := pad (sensorW210 P T r α ε) + fun o : Option ν[r] => (κ/r)*o.elim (-M) s
    (∀ i k, 0 < w (some (.inl ⟨i,k⟩))) ∧
    ∀ i : I, ∀ a : P.Term (0,i), ∀ b : P.Term (1,i),
      0 ≤ w none + (w (some (.inl ⟨(0,i),a⟩)) + w (some (.inl ⟨(1,i),b⟩))) := by
  intro s w
  have hs : ∀ i k, w (some (.inl ⟨i,k⟩)) = numerator280 P T κ v i k / r :=
    signal280 P T r α ε κ M s
  have hp := fun i j => (le_max_left _ _).trans_lt (h i j)
  refine ⟨fun i k => (hs i k).symm ▸ div_pos (hp i k) hr,?_⟩
  intro i a b
  rw [hs,hs]
  have he : w none = -(κ*M)/r := by
    change (0:ℝ) + κ / r * (-M) = _
    ring
  rw [he,← add_div,← add_div]
  exact div_nonneg (by linarith only [(le_max_right _ _).trans_lt (h (0,i) a),hp (1,i) b]) hr.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.numerator280
#print axioms Erdos366.Skeleton.Neutral.pay280
#print axioms Erdos366.Skeleton.Neutral.ready280
