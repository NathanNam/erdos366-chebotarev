import SK1552End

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


open Erdos366.FixedTaps WindowPrice
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped NumberField BigOperators
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
variable {X Y V : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {A : Env X} {B : Env Y} {I : Sector} {f : X → V} {P : Plane} {D : ℝ}
omit [IsGalois ℚ E]

abbrev reading1775 (E : Type) [Field E] [NumberField E] {X : Type}
    [Finite X] [Nonempty X] (A : Env X) :=
  ∀ (v : FinPlace E) (κ : ℝ) (Z : ScaledModel v κ), ℝ → Read Z.series (fun _ => A)

def coded1775 (R : reading1775 E A) (e : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : Test E A, T.Taps ∧
  ∀ v κ (Z : ScaledModel v κ),
    (T.read Z).UB (R v κ Z 1) (Asymptotic.const Z.U ((Module.finrank ℚ E:ℝ) * e + ε)) ∧
    ∀ s : ℝ, 0 ≤ s → R v κ Z s ≤ (T.scale s).read Z

theorem sum1775 {R U : reading1775 E A} {a b : ℝ}
    (h : coded1775 R a) (k : coded1775 U b) :
    coded1775 (E:=E) (A:=A) (fun v κ Z s => R v κ Z s ⊔ U v κ Z s) (a+b) := by
  intro ε hε
  obtain ⟨T,t,hT⟩ := h (ε/2) (by positivity)
  obtain ⟨F,u,hF⟩ := k (ε/2) (by positivity)
  refine ⟨T+F,(Test.all_add _ _ _).mpr ⟨t,u⟩,?_⟩
  intro v κ Z
  rw [Test.read_add]
  constructor
  · rw [show (Module.finrank ℚ E:ℝ)*(a+b)+ε =
        ((Module.finrank ℚ E:ℝ)*a+ε/2)+((Module.finrank ℚ E:ℝ)*b+ε/2) by ring, map_add]
    exact (hT v κ Z).1.sup (hF v κ Z).1
  · intro s hs
    rw [map_add,Test.read_add]
    exact sup_le_sup ((hT v κ Z).2 s hs) ((hF v κ Z).2 s hs)

theorem bottom1775 :
    coded1775 (E:=E) (A:=A) (fun _ _ _ _ => ⊥) 0 := by
  intro ε hε
  refine ⟨0,Test.all_zero _,?_⟩
  intro v κ Z
  rw [Test.read_zero,mul_zero,zero_add]
  refine ⟨(Read.ub_refl _).weaken ?_,fun _ _ => bot_le⟩
  simpa only [map_zero] using (Asymptotic.const_strictMono (u:=Z.U)).monotone hε.le

theorem pull1775 {R : reading1775 E A} {a : ℝ} (h : coded1775 R a)
    {g : Y → X} (loc : B.Local A g) :
    coded1775 (E:=E) (A:=B) (fun v κ Z s => (R v κ Z s).comap (fun _ => g)) a := by
  intro ε hε
  obtain ⟨T,t,hT⟩ := h ε hε
  refine ⟨T.pull loc,?_,?_⟩
  · clear hT
    induction T using Test.induct2 with
    | zero => rw [map_zero]; exact Test.all_zero _
    | tap t h =>
      rw [Test.tap,Test.pull_run,Cmd.pull]
      exact Test.all_tap _ _ _
    | win w D h => exact ((Test.all_win _ w D h).mp t).elim
    | add x y hx hy =>
      rw [map_add]
      exact (Test.all_add _ _ _).mpr ⟨hx ((Test.all_add _ _ _).mp t).1,
        hy ((Test.all_add _ _ _).mp t).2⟩
  · intro v κ Z
    rw [Test.read_pull]
    refine ⟨Read.UB.comap (.of_forall fun _ => loc) (hT v κ Z).1,?_⟩
    intro s hs
    rw [← Test.pull_scale,Test.read_pull]
    exact Read.comap_mono (.of_forall fun _ => loc) ((hT v κ Z).2 s hs)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reading1775
#print axioms Erdos366.Skeleton.Neutral.coded1775
#print axioms Erdos366.Skeleton.Neutral.sum1775
#print axioms Erdos366.Skeleton.Neutral.bottom1775
#print axioms Erdos366.Skeleton.Neutral.pull1775
