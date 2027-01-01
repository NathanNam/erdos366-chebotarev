import SK1495Paired
import SK1500Normal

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


open scoped BigOperators
open Global366.GainLink.Packet WindowPrice Erdos366.FixedTaps Erdos366.RingGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

omit [IsGalois ℚ E] in
theorem codedPlain1501 {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {I : Sector} {f : X → 𝓞 E} (q : Table E A I f)
    (hf : A.Typed I f) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (t : ℝ) :
    (q.test t).read Z = (Test.tap ⟨.full I,f,hf,0⟩ t).read Z := by
  let : NeZero q.modulus := ⟨q.positive.ne'⟩
  have ht : ∀ᶠ _i : Z.ι in (Z.U : Filter Z.ι), A.Typed I (fun w => modO q.modulus (q.label w)) :=
    .of_forall fun _ => q.typed.post _
  rw [Table.test,Test.read_tap,Test.read_tap,WindowPrice.Tap.read,WindowPrice.Tap.read]
  change (Read.tapMod (.full I) t q.modulus q.label : Read Z.series (fun _ => A)) =
    Read.tapMod (.full I) t 0 f
  rw [Read.tapMod_ne_zero,Read.tapMod_eq_tap (c:=.full I) hf]
  change ((Probe.mask (I := I) I 0 (up t)).read
    (fun _ w => modO q.modulus (q.label w)) : Read Z.series (fun _ => A)) = _
  rw [Probe.mask_self,Probe.read_tap ht]
  refine Read.ext fun W x hx => ?_
  rw [World.sees_tap,World.sees_tap,and_iff_right hx,and_iff_right hx]
  exact ⟨fun h => h.of_factors (.of_forall fun _ _ _ => (q.kernel _ _).mp),
    fun h => h.of_factors (.of_forall fun _ _ _ => (q.kernel _ _).mpr)⟩

variable (p : Plan d G) {J : Type} [Fintype J]
  (e : Fin p.A × Alphabet d ≃ Alphabet d × J) (g : J → J → 𝓞 E)
  (i : Alphabet d) {δ : 𝓞 E}
  (C : Fin (batch G) → Extension (batch G) δ →ₗ[𝓞 E] 𝓞 E)
  (y₀ : points1499 d p e i → J → Extension (batch G) δ)
  (h : ∀ j b w, C b (y₀ w j) = (atom1499 d p e i j).value b (w j))

def plain1501 (j : J) (b : Fin (batch G)) :
    (J → Extension (batch G) δ) →ₗ[𝓞 E] 𝓞 E :=
  ∑ k, g j k • ((C b).comp (LinearMap.proj k))

include h in
omit [IsGalois ℚ E] in
theorem plainEval1501 (j : J) (b : Fin (batch G)) :
    (fun w => plain1501 g C j b (y₀ w)) = (localTap1499 d p e g i j b).x := by
  funext w
  simp only [plain1501,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,smul_eq_mul,h,localTap1499]

def plainTable1501 (hh : ∀ j b w, C b (y₀ w j) = (atom1499 d p e i j).value b (w j))
    (j : J) (b : Fin (batch G)) :
    Table E (small1499 d p e i) p.out (fun w => plain1501 g C j b (y₀ w)) :=
  Classical.choice (table_exists E (by
    rw [plainEval1501 d p e g i C y₀ hh j b]
    exact (localTap1499 d p e g i j b).typed))

include h in
omit [IsGalois ℚ E] in
theorem plainRead1501 (j : J) (b : Fin (batch G))
    (q : Table E (small1499 d p e i) p.out (fun w => plain1501 g C j b (y₀ w)))
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (t : ℝ) :
    (q.test t).read Z = (Test.tap (localTap1499 d p e g i j b) t).read Z := by
  have ht : (small1499 d p e i).Typed p.out (fun w => plain1501 g C j b (y₀ w)) := by
    rw [plainEval1501 d p e g i C y₀ h j b]
    exact (localTap1499 d p e g i j b).typed
  rw [codedPlain1501 q ht Z t]
  apply congrArg (fun a => (Test.tap a t).read Z)
  exact Tap.ext rfl (plainEval1501 d p e g i C y₀ h j b) rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.codedPlain1501
#print axioms Erdos366.Skeleton.Neutral.plain1501
#print axioms Erdos366.Skeleton.Neutral.plainEval1501
#print axioms Erdos366.Skeleton.Neutral.plainTable1501
#print axioms Erdos366.Skeleton.Neutral.plainRead1501
