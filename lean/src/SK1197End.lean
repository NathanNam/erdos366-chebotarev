import SK1196End
import SK960End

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


open Real Finset MeasureTheory Profile Sensor Asymptotic
set_option maxHeartbeats 8400000
set_option maxRecDepth 71000
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) (I : Sector)

theorem ready1197 (h l u α β c : ℝ) (hl : 0 < l) (hu : l < u) :
    ∀ᶠ S : ℝ in atTop, ∀ H ≥ S, ∀ m,
      Integrable (lidCost1196 H S h l u α β c) ((L.lab m).μ I (L.b m)) := by
  have hu' := hl.trans hu
  filter_upwards [hinges1196 h l u α β c hu,eventually_gt_atTop (-(α+c)/l),
    eventually_gt_atTop (-(β-c)/u)] with S hs h₁ h₂ H hH m
  have ha : 0 < H*l + (α+c) := by linarith only [(div_lt_iff₀ hl).mp (h₁.trans_le hH)]
  have hb : 0 < S*u + (β-c) := by linarith only [(div_lt_iff₀ hu').mp h₂]
  have hx := integral_ready (L.lab m) I (L.b m) (Radial.hinge 0 (H + -h) ha)
  have hy := integral_ready (L.lab m) I (L.b m) (Radial.hinge 0 (S + h) hb)
  refine (hx.add hy).congr ?_
  filter_upwards [μ_ae_pos (L.lab m) I (L.b m)] with r hr
  exact (hs H hH r hr).symm

theorem side1197 (l u d e C S : ℝ) (hl : 0 < l) (hu : l < u)
    (hc : 0 ≤ C) (hs : 2*C < S) {f g : ℝ → ℝ}
    (hf : ∀ m, Integrable f ((L.lab m).μ I (L.b m)))
    (hg : ∀ m, Integrable g ((L.lab m).μ I (L.b m)))
    (h : ∀ r : ℝ, 0 < r →
      f r - g r + ((if l < r then d/r else 0) + (if u < r then e/r else 0)) ≤
        strip953 S C l r + strip953 S C u r) :
    toll L I f - toll L I g ≤ Asymptotic.const L.U
      (I.mass * (16*C^2/S - (d/l + e/u))) := by
  have hp : ∀ i : Fin 2, 0 < ![l,u] i := by
    intro i
    fin_cases i
    · exact hl
    exact hl.trans hu
  have he : 16*C^2/S = (2:ℝ) * ((1+1:ℕ):ℝ) * (4*C^2/S) := by push_cast; ring
  rw [he,show d/l + e/u = ∑ i : Fin 2, ![d,e] i / ![l,u] i by rw [Fin.sum_univ_two]; rfl]
  refine bound959 (N:=1) L I ![l,u] ![d,e] hp hc hs hf hg ?_
  intro r hr
  unfold correction952 stripSum958
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  exact (h r hr).trans (le_mul_of_one_le_left
    (add_nonneg (nonneg953 hc ..) (nonneg953 hc ..)) (by norm_num))

def change1197 (h l u α β c : ℝ) (S : ℝ) :=
  toll L I (lidCost1196 (S^2) S h l u α β c) -
    toll L I (lidCost1196 (S^2) S h l u 0 0 0)

theorem integrated1197 (h l u α β c C : ℝ) (hl : 0 < l) (hu : l < u)
    (hc : |h| + 2*|α+c|/l ≤ C) (hd : |h| + 2*|β-c|/u ≤ C) :
    ∀ᶠ S : ℝ in atTop, let t := change1197 L I h l u α β c S
    Asymptotic.const L.U (st t) = t ∧
    |st t + I.mass * (α/l + β/u + c*(1/l-1/u))| ≤ I.mass * (16*C^2/S) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (2*C),
    ready1197 L I h l u α β c hl hu, ready1197 L I h l u 0 0 0 hl hu,
    error1196 h l u α β c C hl hu hc hd] with S hS hs ha hb he t
  have hH : S ≤ S^2 := by nlinarith
  have hz : 0 ≤ C := (show 0 ≤ |h| + 2*|α+c|/l by positivity).trans hc
  have h₁ := side1197 L I l u (α+c) (β-c) C S hl hu hz hs (ha _ hH) (hb _ hH)
    (fun r hr => (abs_le.mp (he _ hH r hr)).2)
  have h₂ := side1197 L I l u (-(α+c)) (-(β-c)) C S hl hu hz hs (hb _ hH) (ha _ hH) (by
    intro r hr
    have eq : (if l < r then -(α+c)/r else 0) = -(if l < r then (α+c)/r else 0) := by
      split <;> ring
    have eq' : (if u < r then -(β-c)/r else 0) = -(if u < r then (β-c)/r else 0) := by
      split <;> ring
    rw [eq,eq']
    linarith only [(abs_le.mp (he _ hH r hr)).1])
  have lo := neg_le_neg h₂
  rw [neg_sub (toll L I (lidCost1196 (S^2) S h l u 0 0 0)),← map_neg] at lo
  have heq : Asymptotic.const L.U (st t) = t := const_st lo h₁
  refine ⟨heq,abs_le.mpr ?_⟩
  have left := const_le.mp (lo.trans_eq heq.symm)
  have right := const_le.mp (heq.le.trans h₁)
  simp only [div_eq_mul_inv] at left right ⊢
  constructor <;> linarith only [left,right]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ready1197
#print axioms Erdos366.Skeleton.Neutral.side1197
#print axioms Erdos366.Skeleton.Neutral.change1197
#print axioms Erdos366.Skeleton.Neutral.integrated1197
