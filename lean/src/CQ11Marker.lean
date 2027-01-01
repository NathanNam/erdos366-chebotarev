import CQ11Base
namespace Erdos366.BillIdentity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw ProbeRequest)
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open WindowPrice Profile MeasureTheory
attribute [local instance] Erdos366.Columns.library_profiles
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
variable {X : Type} {A : Env X}

/-- A marker specified before choosing the laboratory. -/
structure Mark (E : Type) [Field E] [NumberField E] {X : Type} (A : Env X) where
  I : Sector
  f : X → 𝓞 E
  h : A.Typed I f
  D : Band
  top : ℝ

def Mark.test (m : Mark E A) : Test E A :=
  Test.win (Win.marker m.I m.f m.h) m.D m.top

def Mark.ask (m : Mark E A) (L : ScaledModel v κ) : Request L.series (fun _ => X) :=
  ⟨L.R, raw (L.win m.I .id 0 (rise 0 m.top (Set.Icc m.D.lo m.D.hi))),
    fun i x => L.glob i (m.f x)⟩

/-- The project window is closed at the right endpoint. The library
uses half-open bands. Only the probes, not the sets, are equal. -/
theorem closed_band (L : ScaledModel v κ) (I : Sector) (D : Band) (t : ℝ) :
    L.view (.full I) .id 0 (D.lid 0 t 0) =
    L.win I .id 0 (rise 0 t (Set.Icc D.lo D.hi)) := by
  rw [L.view_full, Band.lid_zero]
  apply ScaledModel.win_congr_ae (D.window_up 0 t).toRadial
    ((isBand_Icc D.pos D.hi).window_rise 0 t).toRadial
  have h : Set.Ico D.lo D.hi =ᵐ[logHaar] Set.Icc D.lo D.hi := Ico_ae_eq_Icc
  filter_upwards [h] with r hr
  change (r ∈ Set.Ico D.lo D.hi) = (r ∈ Set.Icc D.lo D.hi) at hr
  simp only [Band.up, Band.coe_eq, rise, hr]
  by_cases hr' : r ∈ Set.Icc D.lo D.hi <;> simp only [hr', ite_true, ite_false]

def tests (l : List (Mark E A)) : Test E A := (l.map Mark.test).sum

theorem tests_pure (l : List (Mark E A)) : (tests l).Pure := by
  induction l with
  | nil => exact Test.all_zero _
  | cons m l ih =>
    rw [tests, List.map_cons, List.sum_cons]
    exact (Test.all_add _ _ _).mpr ⟨(Test.all_win _ _ _ _).mpr ⟨rfl,rfl⟩,ih⟩

variable [Finite X] [Nonempty X]

theorem mark_read (m : Mark E A) (L : ScaledModel v κ) :
    m.test.read L = Internal.Read.mk (fun _ => A) (asDemand (m.ask L)) := by
  let p := L.win m.I .id 0 (rise 0 m.top (Set.Icc m.D.lo m.D.hi))
  have hh : ∀ᶠ i in L.U, A.Typed m.I (fun x => L.glob i (m.f x)) :=
    .of_forall fun i _ _ e => congrArg (L.glob i) (m.h e)
  have he := Internal.Probe.read_mk (L := L.series) (A := fun _ => A) (raw p) hh
  unfold raw at he
  rw [Internal.Probe.mk_rep (L := L.series) (I := m.I) (X := L.R) p] at he
  rw [Mark.test, Test.read_win, Win.slope_one (w := Win.marker m.I m.f m.h) rfl, Win.read]
  simp only [Win.marker, closed_band]
  exact he

theorem list_read (l : List (Mark E A)) (L : ScaledModel v κ) :
    (tests l).read L = readList (fun _ => A) (l.map (fun m => m.ask L)) := by
  induction l with
  | nil => exact Test.read_zero L
  | cons m l ih =>
    change (m.test + tests l).read L = _
    rw [Test.read_add, ih, mark_read, List.map_cons, readList]

/-- Exact upstream price of a fixed marker list after a canonical
reading of a fixed background. Repeated markers are allowed. -/
theorem marker_increment (L : ScaledModel v κ) (B : Test E A) (l : List (Mark E A)) :
    let C := Ctx.base L.series (fun _ => A)
    let Δ := C.request (Internal.Read.rep (B.read L)) (fun _ => id)
    Asymptotic.st (sequential (l.map (fun m => m.ask L)) Δ (fun _ => Prod.fst)) =
      L.testPrice.cost (B + tests l) - L.testPrice.cost B := by
  intro C Δ
  have e := after_background (B.read L) (l.map (fun m => m.ask L))
  dsimp only at e
  rw [← list_read, ← Test.read_add] at e
  rw [show sequential _ Δ _ = _ from e, map_sub]
  rfl

end
end Erdos366.BillIdentity
