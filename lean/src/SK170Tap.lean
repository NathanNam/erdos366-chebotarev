import SK146Price

/-! Read a single reduced coordinate at the full output sector. The common
quotient can be finer than the precision used by either of the probes. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] {M r : ℕ} [NeZero M] [NeZero r]
  {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (I : Sector)
  {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- The zero tap in the pull costs no extra observation on a typed assignment. -/
theorem singlePull_read (h : r ∣ M) (P : Probe Z.series I (fun _ => ModO E r))
    (w : X → 𝓞 E) (hw : A.Typed I w) :
    ((P.pull (up 0) (fun _ => (Jets.reduce h).toAddMonoidHom)).read
       (fun _ x => modO M (w x)) : Read Z.series (fun _ => A)) =
      P.read (fun _ x => modO r (w x)) := by
  have typed (n : ℕ) : A.Typed I (fun x => modO n (w x)) :=
    fun _ _ he => congrArg (modO n) (hw he)
  apply le_antisymm
  · refine Read.le_iff.mpr fun W u hu => ?_
    obtain ⟨ha,hP⟩ := (World.sees_read (.of_forall fun _ => typed r)).mp hu
    refine (World.sees_read (.of_forall fun _ => typed M)).mpr
      ⟨ha,World.has_pull.mpr ⟨?_,?_⟩⟩
    · rw [up_zero]
      exact World.has_tap.mpr ⟨ha.typed (.of_forall fun _ => typed M),
        ha.zero.map (fun _ x => modO M (w x))⟩
    · exact hP.congr (.of_forall fun i => funext fun z =>
        (Jets.reduce_modO h (w (u i z))).symm)
  · refine Read.le_iff.mpr fun W u hu => ?_
    obtain ⟨ha,hP⟩ := (World.sees_read (.of_forall fun _ => typed M)).mp hu
    exact (World.sees_read (.of_forall fun _ => typed r)).mpr
      ⟨ha,(World.has_pull.mp hP).2.congr (.of_forall fun i => funext fun z =>
        Jets.reduce_modO h (w (u i z)))⟩

def singlePort (h : r ∣ M) (H : ℝ) : Probe Z.series I (fun _ => ModO E M) :=
  (Probe.tap (up H) : Probe Z.series I (fun _ => ModO E r)).pull
    (up 0) (fun _ => (Jets.reduce h).toAddMonoidHom)

theorem singlePort_cap (h : r ∣ M) {H : ℝ} (hh : 0 ≤ H) :
    (singlePort Z I h H).cap (up 0) =
      Asymptotic.const Z.U (I.mass * (Module.finrank ℚ E : ℝ) * Real.log r * H) := by
  unfold singlePort
  have surj : Function.Surjective (Jets.reduce (K := E) h).toAddMonoidHom :=
    Jets.surj_reduce h
  rw [Probe.cap_pull_of_surjective (fun _ => (Jets.reduce (K := E) h).toAddMonoidHom)
    (Probe.tap (up H) : Probe Z.series I (fun _ => ModO E r))
    (a := up 0) (Probe.tap_mono (by simp [hh]))
    (.of_forall fun _ => surj)]
  rw [Probe.cap,Probe.len_tap,Probe.len_tap,Asymptotic.mk_const,Asymptotic.mk_const,
    ← map_sub,ModO.card,Nat.cast_pow,Real.log_pow,Sector.dot_up,Sector.dot_up]
  congr 1
  ring

theorem singlePort_read (h : r ∣ M) (H : ℝ) (w : X → 𝓞 E) (hw : A.Typed I w) :
    (singlePort Z I h H).read (fun _ x => modO M (w x)) =
      (WindowPrice.Test.tap ⟨.full I, w, hw, r⟩ H).read Z := by
  rw [singlePort,singlePull_read Z I h _ w hw,WindowPrice.Test.read_tap]
  change _ = (Read.tapMod (.full I) H r w : Read Z.series (fun _ => A))
  rw [Read.tapMod_ne_zero,Cut.full_I,Cut.full_J,Probe.mask_self]

end
end Erdos366.Skeleton.Neutral
open Erdos366.Skeleton.Neutral
#print axioms singlePull_read
#print axioms singlePort
#print axioms singlePort_cap
#print axioms singlePort_read
