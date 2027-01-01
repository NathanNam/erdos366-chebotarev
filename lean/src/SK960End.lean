import SK959End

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


open MeasureTheory Finset Profile Sensor Asymptotic
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) (I : Sector) {N : ℕ} {S C : ℝ}
local notation "J₀" => Fin (N+1)
set_option maxHeartbeats 6800000
set_option maxRecDepth 34000

theorem top960 {D : Type} (f : D → ℝ → ℝ)
    (hf : ∀ i, Radial 0 (fun r => max 0 (f i r))) (s : Finset D) (hs : s.Nonempty) :
    Radial 0 (fun r => max 0 (s.sup' hs (fun i => f i r))) := by
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | insert i s _ ih =>
    rcases s.eq_empty_or_nonempty with e|h
    · subst s
      simp only [insert_empty_eq,sup'_singleton]
      exact hf i
    have he : (fun r => max 0 ((insert i s).sup' hs (fun j => f j r))) =
        fun r => max (max 0 (f i r)) (max 0 (s.sup' h (fun j => f j r))) := by
      funext r
      rw [sup'_insert h]
      change max (0:ℝ) (max (f i r) (s.sup' h (fun j => f j r))) = _
      rw [max_assoc (0:ℝ) (f i r), max_left_comm (f i r) 0, ← max_assoc (0:ℝ) (0:ℝ), max_self]
    rw [he]
    exact (hf i).sup (ih h)

theorem radial960 (H : ℝ) (h d : J₀ → ℝ) (hd : ∀ j, 0 < d j) :
    Radial 0 (baseline952 H h d) := by
  apply top960 (fun j r => H - h j - ∑ i ∈ Iic j, d i/r)
  intro j
  have hs : 0 < ∑ i ∈ Iic j, d i := sum_pos (fun i _ => hd i) ⟨j,mem_Iic.mpr le_rfl⟩
  simpa only [Finset.sum_div] using Radial.hinge 0 (H-h j) hs

theorem compare960 [Bose] (H : ℝ) (l h d δ : J₀ → ℝ) (p q : J₀ → ℝ → ℝ)
    (hl : ∀ i, 0 < l i) (hd : ∀ i, 0 < d i) (hw : ∀ i, 0 ≤ d i + δ i)
    (hp : ∀ i, Radial 0 (p i)) (hq : ∀ i, Radial 0 (q i))
    (hc : 0 ≤ C) (hs : 2*C < S)
    (hv : ∀ r, 0 < r → (∑ i, max 0 (p i r - q i r - (d i+δ i)/r)) -
      baseline952 H h d r + correction952 l δ r ≤ 2 * stripSum958 S C l r) :
    fee945 L (Cut.full I) q p (fun i => d i+δ i) - toll L I (baseline952 H h d) ≤
      Asymptotic.const L.U (I.mass * ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*C^2/S) - ∑ i, δ i/l i)) := by
  let f := fun i r => max 0 (p i r - q i r - (d i+δ i)/r)
  have hi (i) : Radial 0 (f i) := by
    apply (hp i).of_le
    · exact measurable_const.max (((hp i).measurable.sub (hq i).measurable).sub
        (measurable_const.div measurable_id'))
    · exact fun _ _ => le_max_left ..
    exact fun r hr => max_le ((hp i).le hr) ((sub_le_self _ (div_nonneg (hw i) hr.le)).trans
      (sub_le_self _ ((hq i).le hr)))
  have ht : fee945 L (Cut.full I) q p (fun i => d i+δ i) =
      toll L I (fun r => ∑ i, f i r) := by
    unfold fee945 toll
    rw [← mk_sum]
    refine congrArg _ (funext fun k => ?_)
    exact (integral_finsetSum univ (fun i _ => integral_ready _ _ _ (hi i))).symm
  rw [ht]
  exact bound959 L I l δ hl hc hs
    (fun m => integrable_finsetSum _ fun i _ => integral_ready _ _ _ (hi i))
    (fun m => integral_ready _ _ _ (radial960 H h d hd)) hv

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.top960
#print axioms Erdos366.Skeleton.Neutral.radial960
#print axioms Erdos366.Skeleton.Neutral.compare960
