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


open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {A : Env X} {B : Env Y} {b : Family X} {e : ℝ}

def extends1503 (T : Test E A) (b : Family X) (e : ℝ) : Prop :=
  T.Taps ∧ ∀ {Z : Type} [Finite Z] [Nonempty Z] {D : Env Z} {f : Z → X} (h : D.Local A f)
  {v : FinPlace E} {κ : ℝ} (L₀ : ScaledModel v κ) {a c : Family Z} {u : ℝ},
    Covers L₀ D a c u →
    ∃ w : Family Z,
      ((Test.pull h T).read L₀).Realizes (fun i => w (L₀.series.lab i)) ∧
      Covers L₀ D (fun P => a P + w P) (fun P => c P + (b P).comap f) (u + e)

omit [IsGalois ℚ E] [Finite X] [Nonempty X] in
theorem realizePull1503 {V : Type} {I : Sector} {g : X → V}
    (q : Table E A I g) {f : Y → X} (hf : B.Local A f)
    {v : FinPlace E} {κ : ℝ} (L₀ : ScaledModel v κ) (s : ℝ) :
    ((Test.pull hf (q.test s)).read L₀).Realizes
      (fun i => Body.tap (L₀.series.lab i) (up s) (g ∘ f)) := by
  let r : Table E B I (g ∘ f) :=
    ⟨q.label ∘ f, q.typed.comp hf, q.modulus, q.positive, fun a b => q.kernel (f a) (f b)⟩
  have he : Test.pull hf (q.test s) = r.test s := by
    rw [Table.test,Test.tap,Test.pull_run]
    rfl
  rw [he]
  exact r.realizes L₀ s

omit [IsGalois ℚ E] [Nonempty X] in
theorem fixedCode1503 (h : Erdos366.TwoCuts.Account A b e) :
    ∃ T : Test E A, extends1503 T b e := by
  induction h with
  | zero =>
    refine ⟨0,Test.all_zero _,?_⟩
    intro Z _ _ D f h v κ L₀ a c u s
    refine ⟨fun _ => 0,?_,?_⟩
    · rw [map_zero,Test.read_zero]
      exact Internal.Read.realizes_bot
    · simpa only [comap_zero,add_zero] using s
  | floor _ g ih =>
    obtain ⟨T,ht,ih⟩ := ih
    refine ⟨T,ht,?_⟩
    intro Z _ _ D f h v κ L₀ a c u s
    obtain ⟨w,hw,p⟩ := ih h L₀ s
    refine ⟨w,hw,?_⟩
    simp only [comap_add,comap_tap,← add_assoc]
    exact p.floor (g ∘ f)
  | @scalar b e _ V I g ht l ih =>
    obtain ⟨T,taps,ih⟩ := ih
    obtain ⟨q⟩ := table_exists E ht
    refine ⟨T + q.test l,(Test.all_add _ _ _).mpr ⟨taps,q.taps l⟩,?_⟩
    intro Z _ _ D f h v κ L₀ a c u s
    obtain ⟨w,hw,p⟩ := ih h L₀ s
    simp only [map_add,Test.read_add,comap_add,comap_tap,← add_assoc]
    refine ⟨fun P => w P + tap P (up l) (g ∘ f),hw.sup (realizePull1503 q h L₀ l),?_⟩
    simp only [← add_assoc]
    exact p.scalar (g ∘ f) l
  | sloped _ ht budget ih =>
    obtain ⟨T,taps,ih⟩ := ih
    refine ⟨T,taps,?_⟩
    intro Z _ _ D f h v κ L₀ a c u s
    obtain ⟨w,hw,p⟩ := ih h L₀ s
    refine ⟨w,hw,?_⟩
    simp only [comap_add,comap_tap,← add_assoc]
    exact p.sloped (ht.comp h) budget

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extends1503
#print axioms Erdos366.Skeleton.Neutral.realizePull1503
#print axioms Erdos366.Skeleton.Neutral.fixedCode1503
