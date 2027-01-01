import SK1692End
import SK141Jets
import SK212Mass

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


open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open MeasureTheory Set
variable {C : Type} [Fintype C] (r : Readings E C G)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (g : Gal(E/ℚ))

theorem closed1781 (hκ : 0 < κ) (j prec root : ℕ) (D : Band)
    (H : ℝ) (X : r.Ω → 𝓞 E) :
    jet1559 r Z g j prec root (Icc D.lo D.hi) H X =
      jet1559 r Z g j prec root D H X := by
  have e : rise 0 H (Icc D.lo D.hi) =ᵐ[logHaar] rise 0 H D := by
    have h : Ico D.lo D.hi =ᵐ[logHaar] Icc D.lo D.hi := Ico_ae_eq_Icc
    filter_upwards [h] with z hz
    change (z ∈ Ico D.lo D.hi) = (z ∈ Icc D.lo D.hi) at hz
    by_cases b : z ∈ Icc D.lo D.hi <;> simp [Band.coe_eq, rise, hz, b]
  unfold jet1559 arithmetic
  rw [base_shift, base_shift, base_ae Z r.out prec root _ hκ
    ((isBand_Icc D.pos D.hi).window_rise 0 H) (D.isBand.window_rise 0 H) e]

theorem change1781 (hκ : 0 < κ) {J j N l m l' m' : ℕ}
    (hJ : 1 ≤ J) (hj : j ≤ J) (hn : 1 ≤ N)
    (hl : J + N - 1 ≤ l) (hm : l < m) (hl' : l ≤ l') (hm' : l' < m')
    (D : Band) {H : ℝ} (hh : 0 ≤ H)
    (ht : D.hi * H ≤ top v.resPrime N l m)
    (ht' : D.hi * H ≤ top v.resPrime N l' m')
    (X : r.Ω → 𝓞 E) (hx : r.env.Typed r.out X) :
    jet1559 r Z g j l m (Icc D.lo D.hi) H X = jet1559 r Z g j l' m' D H X := by
  have budget (u : ℝ) (hu : D.hi * H ≤ u) :
      ∀ᵐ z ∂logHaar, z ∈ D → z * rise 0 H D z ≤ u := by
    refine Eventually.of_forall fun z hz => ?_
    rw [rise_of_mem _ _ hz, max_eq_right hh]
    exact (mul_le_mul_of_nonneg_right hz.2.le hh).trans hu
  have e := Erdos366.Rho.compatibility Z r.out (incl v) g 0 hκ hJ hn hj hl hl' hm hm'
    D.isBand (D.isBand.window_rise 0 H) (Eventually.of_forall fun _ hz => rise_of_notMem _ _ hz)
    (budget _ ht) (budget _ ht')
  rw [closed1781 r Z g hκ j l m D H X]
  unfold jet1559
  rw [← e]
  let X' (k : ℕ) (_ : Z.ι) (x : r.Ω) := modO (v.resPrime.val ^ k) (X x)
  have typed (k : ℕ) : ∀ᶠ i in Z.U, r.env.Typed r.out (X' k i) :=
    .of_forall fun _ _ _ eq => congrArg (modO (v.resPrime.val ^ k)) (hx eq)
  refine Read.ext fun W y hy => ?_
  have see : W.Has (Probe.tap (up 0) : Probe Z.series r.out _)
      (fun i ω => X' l' i (y i ω)) := by
    rw [up_zero, World.has_tap]
    exact ⟨hy.typed (typed l'), hy.zero.map (X' l')⟩
  have redX (i : Z.ι) (x : r.Ω) : Erdos366.Rho.red Z E hl' i (X' l' i x) = X' l i x :=
    lower_mod v.resPrime hl' (X x)
  erw [World.sees_read (typed l), World.sees_read (typed l')]
  rw [World.has_pull (f := Erdos366.Rho.red Z E hl'),
    and_iff_right see]
  simp only [redX]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.closed1781
#print axioms Erdos366.Skeleton.Neutral.change1781
