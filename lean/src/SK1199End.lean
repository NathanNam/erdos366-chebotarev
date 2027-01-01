import SK1198End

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


open MeasureTheory Real Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 9300000
set_option maxRecDepth 85000
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) [L.WindowLaws] (I : Cut)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {y : ∀ j, X j → L.R j}
    (hy : ∀ᶠ j in L.U, (A j).Typed I.I (y j))

include hy in
theorem side1199 {S C : ℝ} (B : Band) (hc : 0 ≤ C) (hs : 4*C < S)
    {f g : ℝ → ℝ} (hf : Radial 0 f) (hg : Radial 0 g)
    (he : ∀ r, 0 < r → |f r - g r| ≤
      strip953 S (2*C) B.lo r + strip953 S (2*C) B.hi r) :
    ((L.view I .id 0 f).read y : Read L.series A).UB
      ((L.view I .id 0 g).read y) (Asymptotic.const L.U (I.J.mass * (32*C^2/S))) := by
  have hs' : 2*C < S := by linarith
  have hc' := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc
  obtain ⟨hl,el⟩ := exact954 B.pos hc' hs'
  obtain ⟨hu,eu⟩ := exact954 (B.pos.trans B.lt) hc' hs'
  let p := fun r => max (f r - g r) 0
  have hp (r) : 0 ≤ p r := le_max_right ..
  have hq : ∀ᵐ r ∂logHaar, p r ≤ strip953 S (2*C) B.lo r + strip953 S (2*C) B.hi r :=
    logHaar_ae_pos.mono fun r hr => (max_le (le_abs_self _) (abs_nonneg _)).trans (he r hr)
  have hi : Integrable p logHaar := (hl.add hu).mono'
    (((hf.measurable.sub hg.measurable).max measurable_const).aestronglyMeasurable)
    (hq.mono fun r h => by rw [Real.norm_eq_abs,abs_of_nonneg (hp r)]; exact h)
  refine (Probe.read_ub hy _ _).weaken ?_
  rw [L.view_defect hf hg hi,Shape.card_id,Nat.cast_one,one_mul,const_le]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  refine (integral_mono_ae hi (hl.add hu) hq).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hl hu, el, eu]
  have h₀ := length955 hc' (show 2*(2*C) < S by linarith)
  exact (add_le_add h₀ h₀).trans_eq (by ring)

include hy in
theorem compare1199 (B : Band) (h a α β c C : ℝ)
    (ha : |a| + 2*|α|/B.lo ≤ C) (hb : |a| + 2*|β|/B.lo ≤ C)
    (ht : |h-a| + 2*|c|/B.lo ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ H ≥ S,
      let f := clipped1198 H S h a B.lo B.hi α β c
      let g := B.lid 0 (h-a) c
      let R : Read L.series A := (L.view I .id 0 f).read y
      let T : Read L.series A := (L.view I .id 0 g).read y
      let d := Asymptotic.const L.U (I.J.mass * (32*C^2/S))
      R.UB T d ∧ T.UB R d := by
  have hl := B.pos
  have hc : 0 ≤ C := (show 0 ≤ |a| + 2*|α|/B.lo by positivity).trans ha
  filter_upwards [eventually_gt_atTop (4*C),eventually_gt_atTop (-α/B.lo)]
    with S hs ha' H hH f g R T d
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
#print axioms Erdos366.Skeleton.Neutral.side1199
#print axioms Erdos366.Skeleton.Neutral.compare1199
