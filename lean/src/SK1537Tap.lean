import SK1505From
import SK266End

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


open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TwoCuts
open scoped BigOperators NumberField
set_option maxHeartbeats 4900000
set_option maxRecDepth 16500

omit [IsGalois ℚ E]

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {b : Family X} {e : ℝ} {B : Test E A}
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    {Q : Type} [Finite Q] [AddCommGroup Q] {J : Sector} {f : X → Q}

omit [NumberField E] [Finite X] [Nonempty X] in
theorem unchanged1537 (B : Test E A) (h : A.Local A id) : Test.pull h B = B := by
  induction B using Test.induct2 with
  | zero => exact map_zero _
  | tap t d => rw [Test.tap, Test.pull_run]; rfl
  | win w D d => rw [Test.win, Test.pull_run]; rfl
  | add _ _ h₁ h₂ => rw [map_add, h₁, h₂]

theorem transferRead1537 (hc : extends1503 B b e) (D : Test E A) :
    |(Erdos366.TwoCuts.actual Z A b).eval (D.read Z) (fun _ => id) -
      ((B+D).read Z).cost + (B.read Z).cost| ≤ Asymptotic.const Z.U e := by
  have zero : Erdos366.TwoCuts.Covers Z A (fun _ => 0) (fun _ => 0) 0 := by
    intro Γ _ _
    rw [map_zero]
    exact .start
  have h : A.Local A id := fun _ _ _ r => r
  obtain ⟨w,hw,H⟩ := hc.2 h Z zero
  rw [unchanged1537] at hw
  simp only [zero_add, Body.comap_id] at H
  have cmp := chain_eval (H (Ctx.base Z.series (fun _ => A)) rfl
    (fun _ => holds_tap)) (D.read Z) (fun _ => id)
  rw [body_background hw, sub_sub_eq_add_sub, add_sub_right_comm] at cmp
  exact cmp

theorem evalCode1537 (hf : A.Typed J f) (code : Q → 𝓞 E) (hi : Function.Injective code) (h : ℝ) :
    (Erdos366.TwoCuts.actual Z A b).eval
      ((Test.tap ⟨.full J,code ∘ f,hf.post code,0⟩ h).read Z) (fun _ => id) =
      Erdos366.ReplaceGate.charge (Erdos366.TwoCuts.actual Z A b) (fun _ => f) h := by
  let Γ := Erdos366.TwoCuts.actual Z A b
  have hx : Γ.Assigns (fun _ => A) (fun _ => id) :=
    (Ctx.assigns_base Z.series (fun _ => A)).ext (Ctx.more_ext _ _)
  have eq : (Test.tap ⟨.full J,code ∘ f,hf.post code,0⟩ h).read Z =
      (Read.tap (up h) (fun _ => f) : Read Z.series (fun _ => A)) := by
    rw [Test.read_tap,Tap.read]
    change (Read.tapMod (.full J) h 0 (code ∘ f) : Read Z.series (fun _ => A)) = _
    rw [Read.tapMod_eq_tap (c := .full J) (hf.post code)]
    refine Read.ext fun W x hx' => ?_
    rw [World.sees_tap,World.sees_tap,and_iff_right hx',and_iff_right hx']
    exact ⟨fun a => a.of_factors (.of_forall fun _ _ _ h₁ => hi h₁),
      fun a => a.of_factors (.of_forall fun _ _ _ h₁ => congrArg code h₁)⟩
  rw [eq,Erdos366.ReplaceGate.charge,Ctx.inc_tap]
  have pe := Internal.Read.realizes_tap (up h) (fun _ => f) hx
  simp only [Body.comap_id] at pe
  exact pe

theorem chargeTap1537 (hc : extends1503 B b e) (hf : A.Typed J f)
    (code : Q → 𝓞 E) (hi : Function.Injective code) (h w : ℝ)
    (lower : Asymptotic.const Z.U w ≤
      Erdos366.ReplaceGate.charge (Erdos366.TwoCuts.actual Z A b) (fun _ => f) h) :
    Z.testPrice.cost B + w - e ≤ Z.testPrice.cost (B + Test.tap ⟨.full J,code ∘ f,hf.post code,0⟩ h) := by
  have p := (abs_le.mp (transferRead1537 Z hc
    (Test.tap ⟨.full J,code ∘ f,hf.post code,0⟩ h))).2
  rw [evalCode1537 Z hf code hi h] at p
  apply (Asymptotic.const_le (u := Z.U)).mp
  rw [map_sub,map_add,Z.const_testPrice,Z.const_testPrice]
  rw [sub_le_iff_le_add, add_comm _ (Asymptotic.const Z.U e)]
  rw [add_comm, ← add_sub_assoc, sub_le_iff_le_add] at p
  exact (add_le_add le_rfl lower).trans p

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unchanged1537
#print axioms Erdos366.Skeleton.Neutral.transferRead1537
#print axioms Erdos366.Skeleton.Neutral.evalCode1537
#print axioms Erdos366.Skeleton.Neutral.chargeTap1537
