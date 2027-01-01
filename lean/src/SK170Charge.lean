import SK170Defect
import SK170Tap
import SK142Reduced

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Calibration
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 6000
variable {E : Type} [Field E] [NumberField E] {M r : ℕ} [NeZero M] [NeZero r]
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
  {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- Read one actual prefix above a context already supplying J. The
intersection is on the common modulus M, before taking standard parts. -/
theorem singleCharge (h : r ∣ M) {H : ℝ} (hh : 0 ≤ H)
    (w : X → 𝓞 E) (hw : A.Typed I w)
    (J : Probe Z.series I (fun _ => ModO E M))
    (B : Read Z.series (fun _ => A))
    (hj : J.read (fun _ x => modO M (w x)) ≤ B) :
    ((WindowPrice.Test.tap ⟨.full I, w, hw, r⟩ H).read Z).UB B
      (Asymptotic.const Z.U (I.mass * (Module.finrank ℚ E : ℝ) * Real.log r * H) -
        (singlePort Z I h H ⊓ J).cap (up 0)) := by
  have ht : ∀ᶠ _ in (Z.U : Filter Z.ι), A.Typed I (fun x => modO M (w x)) :=
    .of_forall fun _ => hw.post (modO M)
  have hdef : ((singlePort Z I h H).read (fun _ x => modO M (w x)) :
      Read Z.series (fun _ => A)).UB (J.read (fun _ x => modO M (w x)))
        ((singlePort Z I h H).defect J) :=
    Erdos366.Register.Supply.readDefect (A := fun _ => A) ht (singlePort Z I h H) J
  rw [singlePort_read Z I h H w hw, Probe.defect_eq_sub_inf] at hdef
  rw [← singlePort_cap Z I h hh, Probe.cap, Probe.cap, sub_sub_sub_cancel_right]
  exact hdef.mono le_rfl hj

/-- A finite collection of readings can all use the same background.
There is no independence premise on the values read. -/
theorem chargeSum {ι : Type} [Fintype ι] {S : ι → Read Z.series (fun _ => A)}
    {B : Read Z.series (fun _ => A)} {e : ι → Asymptotic Z.U}
    (h : ∀ i, (S i).UB B (e i)) :
    (Finset.univ.sup S).UB B (∑ i, e i) := by
  have ha : (Finset.univ.sup S).UB (Finset.univ.sup (fun _ : ι => B)) (∑ i, e i) :=
    Read.ub_finset_sup (fun i _ => h i)
  exact ha.mono le_rfl (Finset.sup_le fun _ _ => le_rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.singleCharge
#print axioms Erdos366.Skeleton.Neutral.chargeSum
