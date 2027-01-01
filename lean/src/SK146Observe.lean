import SK146Quotient

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Calibration
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] {m r : ℕ} [NeZero m] [NeZero r]
    {C X : Type} [Fintype C] [Finite X] [Nonempty X] {A : Env X}
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) {I : Sector}

omit [NeZero m] [NeZero r] in
theorem sumReadings {B D : Type} [Fintype B] [Fintype D]
    (T : WindowPrice.Test E A) (f : B × D → C → WindowPrice.Test E A)
    (P : B × D → Read Z.series (fun _ => A))
    (h : ∀ j c, (f j c).read Z ≤ P j) :
    (T + ∑ i, ∑ k, ∑ c, f (i,k) c).read Z ≤
      T.read Z ⊔ Finset.univ.sup P := by
  rw [WindowPrice.Test.read_add]
  refine sup_le_sup le_rfl ?_
  simp only [WindowPrice.Test.read_sum]
  exact Finset.sup_le fun i _ => Finset.sup_le fun k _ => Finset.sup_le fun c _ =>
    (h (i,k) c).trans (Finset.le_sup (f := P) (Finset.mem_univ (i,k)))

theorem readCoordinate (h : r ∣ m) (d H : ℝ) (f : C → X → 𝓞 E)
    (hf : ∀ c, A.Typed I (f c)) (c : C) :
    (Read.tapMod (.full I) H r (f c) : Read Z.series (fun _ => A)) ≤
    (prefixPort (E := E) C Z.series I h d H).read
      (fun _ x i => modO m (f i x)) := by
  rw [Read.tapMod_ne_zero, Cut.full_I, Cut.full_J, Probe.mask_self]
  have hv : A.Typed I (fun x i => modO m (f i x)) :=
    fun _ _ he => funext fun i => congrArg (modO m) (hf i he)
  have ht : A.Typed I (fun x => modO r (f c x)) :=
    fun _ _ he => congrArg (modO r) (hf c he)
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨ha,hu⟩ := (World.sees_read (.of_forall fun _ => hv)).mp hx
  have ha' := (World.has_tap.mp (World.has_pull.mp hu).2).2
  refine (World.sees_read (.of_forall fun _ => ht)).mpr
    ⟨ha,World.has_tap.mpr ⟨ha.typed (.of_forall fun _ => ht),?_⟩⟩
  exact (ha'.map (fun _ w => w c)).congr
    (.of_forall fun i => funext fun w => Jets.reduce_modO h (f c (x i w)))

end
end Erdos366.Skeleton.Neutral
