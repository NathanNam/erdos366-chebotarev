import SK1225End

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
theorem ready1226 (h l u α β c : ℝ) (hl : 0 < l) (hu : l < u) :
    ∀ᶠ S : ℝ in atTop, ∀ H ≥ S, ∀ (L : ScaledModel v κ) (I : Sector), ∀ m,
      Integrable (lidCost1196 H S h l u α β c) ((L.lab m).μ I (L.b m)) := by
  have hu' := hl.trans hu
  filter_upwards [hinges1196 h l u α β c hu,eventually_gt_atTop (-(α+c)/l),
    eventually_gt_atTop (-(β-c)/u)] with S hs h₁ h₂ H hH L I m
  have ha : 0 < H*l + (α+c) := by linarith only [(div_lt_iff₀ hl).mp (h₁.trans_le hH)]
  have hb : 0 < S*u + (β-c) := by linarith only [(div_lt_iff₀ hu').mp h₂]
  have hx := integral_ready (L.lab m) I (L.b m) (Radial.hinge 0 (H + -h) ha)
  have hy := integral_ready (L.lab m) I (L.b m) (Radial.hinge 0 (S + h) hb)
  refine (hx.add hy).congr ?_
  filter_upwards [μ_ae_pos (L.lab m) I (L.b m)] with r hr
  exact (hs H hH r hr).symm

theorem integrated1226 (h l u α β c C : ℝ) (hl : 0 < l) (hu : l < u)
    (hc : |h| + 2*|α+c|/l ≤ C) (hd : |h| + 2*|β-c|/u ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ (L : ScaledModel v κ) (I : Sector), let t := change1197 L I h l u α β c S
    Asymptotic.const L.U (st t) = t ∧
    |st t + I.mass * (α/l + β/u + c*(1/l-1/u))| ≤ I.mass * (16*C^2/S) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (2*C),
    ready1226 (v:=v) (κ:=κ) h l u α β c hl hu, ready1226 (v:=v) (κ:=κ) h l u 0 0 0 hl hu,
    error1196 h l u α β c C hl hu hc hd] with S hS hs ha hb he L I t
  have hH : S ≤ S^2 := by nlinarith
  have hz : 0 ≤ C := (show 0 ≤ |h| + 2*|α+c|/l by positivity).trans hc
  have h₁ := side1197 L I l u (α+c) (β-c) C S hl hu hz hs (ha _ hH L I) (hb _ hH L I)
    (fun r hr => (abs_le.mp (he _ hH r hr)).2)
  have h₂ := side1197 L I l u (-(α+c)) (-(β-c)) C S hl hu hz hs (hb _ hH L I) (ha _ hH L I) (by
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

open ScaledModel

theorem compare1226 (B : Band) (h a α β c C : ℝ)
    (ha : |a| + 2*|α|/B.lo ≤ C) (hb : |a| + 2*|β|/B.lo ≤ C)
    (ht : |h-a| + 2*|c|/B.lo ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ H ≥ S, ∀ (L : ScaledModel v κ) (I : Cut)
      {X : L.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
      {A : ∀ k, Env (X k)} {y : ∀ k, X k → L.R k},
      (∀ᶠ k in L.U, (A k).Typed I.I (y k)) →
      let f := clipped1198 H S h a B.lo B.hi α β c
      let g := B.lid 0 (h-a) c
      let R : Read L.series A := (L.view I .id 0 f).read y
      let T : Read L.series A := (L.view I .id 0 g).read y
      let d := Asymptotic.const L.U (I.J.mass * (32*C^2/S))
      R.UB T d ∧ T.UB R d := by
  have hl := B.pos
  have hc : 0 ≤ C := (show 0 ≤ |a| + 2*|α|/B.lo by positivity).trans ha
  filter_upwards [eventually_gt_atTop (4*C),eventually_gt_atTop (-α/B.lo)]
    with S hs ha' H hH L I X _ _ A y hy f g R T d
  have hp : 0 < H*B.lo+α := by linarith only [(div_lt_iff₀ hl).mp (ha'.trans_le hH)]
  have hf : Radial 0 f := by
    apply (Radial.hinge 0 (H-a) hp).of_le
    · unfold f clipped1198
      fun_prop
    · exact fun _ _ => le_max_left ..
    intro r _
    apply max_le_max le_rfl
    rw [sub_right_comm H a]
    exact sub_le_sub ((min_le_left ..).trans (min_le_left ..)) le_rfl
  have hg : Radial 0 g := (B.window_lid ..).toRadial
  have he := clip1198 B H S h a α β c C ha hb ht (by linarith) hH
  refine ⟨side1199 L I hy B hc hs hf hg he,side1199 L I hy B hc hs hg hf ?_⟩
  intro r hr
  rw [abs_sub_comm]
  exact he r hr

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ready1226
#print axioms Erdos366.Skeleton.Neutral.integrated1226
#print axioms Erdos366.Skeleton.Neutral.compare1226
