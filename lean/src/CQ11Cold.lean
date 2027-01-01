import CQ11Marker
import CQ11System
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
open WindowPrice
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {D : Env Y}

/-- After taking the observed output taps O over the pure background B,
use the true successive marker price over their canonical joint context. -/
def labBill (L : ScaledModel v κ) (B O : Test E A) (l : List (Mark E A)) :=
  let C := Ctx.base L.series (fun _ => A)
  let Δ := C.request (Internal.Read.rep ((B+O).read L)) (fun _ => id)
  L.testPrice.cost (B+O) - L.testPrice.cost B +
    Asymptotic.st (sequential (l.map (fun m => m.ask L)) Δ (fun _ => Prod.fst))

theorem lab_identity (L : ScaledModel v κ) (B O : Test E A) (l : List (Mark E A)) :
    labBill L B O l = L.testPrice.cost (B + (O + tests l)) - L.testPrice.cost B := by
  have h := marker_increment L (B+O) l
  dsimp only [labBill] at *
  rw [h,add_assoc]
  abel

def feeFactor (m : Mark E A) :=
  WindowPrice.psi (m.D.lo / m.D.hi) + (Win.marker m.I m.f m.h).rms

omit [Nonempty X] in
theorem fee_sum (O : Test E A) (ho : O.Taps) (l : List (Mark E A)) :
    (O + tests l).fee = (l.map fun m => m.I.mass * m.D.width * feeFactor m).sum := by
  rw [map_add, ho.fee, zero_add]
  induction l with
  | nil => exact map_zero _
  | cons m l ih =>
    change Test.fee (m.test + tests l) = _
    rw [map_add,ih,List.map_cons,List.sum_cons,Mark.test,Test.win,Test.fee_run]
    rfl

omit [Nonempty X] in
/-- Each old band pays at most 1/M times the supplied factor bound.
The list sum counts repetitions, including repeated packet indices. -/
theorem fee_bound (O : Test E A) (ho : O.Taps) (l : List (Mark E A))
    {M R : ℝ} (hm : 0 < M) (hr : 0 ≤ R)
    (bounds : ∀ m ∈ l, M ≤ m.D.lo ∧ feeFactor m ≤ R) :
    (O + tests l).fee ≤ (l.map fun m => m.I.mass).sum * (1/M) * R := by
  rw [fee_sum O ho l]
  induction l with
  | nil => simp
  | cons m l ih =>
    obtain ⟨low,high⟩ := bounds m List.mem_cons_self
    have hw : m.D.width ≤ 1 / M :=
      (sub_le_self _ (one_div_pos.mpr (m.D.pos.trans m.D.lt)).le).trans
        (one_div_le_one_div_of_le hm low)
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul,add_mul]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left high (mul_nonneg m.I.mass_pos.le m.D.width_pos.le)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw m.I.mass_pos.le) hr))
      (ih fun a ha => bounds a (List.mem_cons_of_mem _ ha))

open Erdos366.DigitPrice Erdos366.BillGate Erdos366.BatchGate
variable {β K : Type} [Fintype β] [Fintype K]

/-- Specialization of the existing pointwise theorem to fixed upstream
tests. A single pair of alphabets must work for every lab. -/
theorem paired_cold (S : WindowPrice.System E)
    {tag : β → Sector} {R₀ : K → List (Entry β E)} {R : List (Entry β E)}
    {c : β → ℝ} {G n : ℕ} {M ε C B η ω : ℝ}
    {b o : Test E A} {b' o' : Test E D} {l : List (Mark E A)} {l' : List (Mark E D)}
    (hκ : 0 < κ) (hb : b.Taps) (ho : o.Taps) (hb' : b'.Taps) (ho' : o'.Taps)
    (he : 0 ≤ ε) (hn : 0 ≤ η) (hw : 0 < ω) (hB : 0 ≤ B)
    (pos : 0 < (Fintype.card K:ℝ) * batch G * ω)
    (pairs : ∀ L : ScaledModel v κ, ∃ H,
      Paired tag R₀ R c G n M κ ε C B η ω (labBill L b o l) (labBill L b' o' l') H) :
    netCost S.C b (o + tests l) (∑ a, capacity (batch G) tag ε (R₀ a))
      ((Fintype.card K:ℝ) * batch G * ω) ≤
    netCost S.C b' (o' + tests l') (∑ a, capacity (batch G) tag ε (R₀ a ++ R))
      ((Fintype.card K:ℝ) * batch G * ω) + loss G n C B η ε +
    κ * ((o + tests l).fee / v.place.weight) / ((Fintype.card K:ℝ) * batch G * ω) := by
  apply cold_transfer S hκ hb hb'
    ((Test.all_add _ _ _).mpr ⟨ho.pure, tests_pure l⟩)
    ((Test.all_add _ _ _).mpr ⟨ho'.pure, tests_pure l'⟩) pos
  intro L
  obtain ⟨H,h⟩ := pairs L
  have w := (pointwise h he hn hw hB pos).2.2.2
  rw [lab_identity,lab_identity] at w
  exact w


/-- An actual zero-scale laboratory for each desired tolerance. It can
depend on the fixed comparison and δ. This is one affine inequality
at a time, with exact agreement on the entire pure-tap fragment. -/
theorem cold_witness
    {tag : β → Sector} {R₀ : K → List (Entry β E)} {R : List (Entry β E)}
    {c : β → ℝ} {G n : ℕ} {M ε C B η ω : ℝ}
    {b o : Test E A} {b' o' : Test E D} {l : List (Mark E A)} {l' : List (Mark E D)}
    (hκ : 0 < κ) (hb : b.Taps) (ho : o.Taps) (hb' : b'.Taps) (ho' : o'.Taps)
    (he : 0 ≤ ε) (hn : 0 ≤ η) (hw : 0 < ω) (hB : 0 ≤ B)
    (pos : 0 < (Fintype.card K:ℝ) * batch G * ω)
    (pairs : ∀ L : ScaledModel v κ, ∃ H,
      Paired tag R₀ R c G n M κ ε C B η ω (labBill L b o l) (labBill L b' o' l') H) :
    ∃ S : WindowPrice.System E, ∀ δ : ℝ, 0 < δ →
    ∃ Z : ScaledModel S.v₀ 0, Z.testPrice.SameTaps S.C ∧
    netCost Z.testPrice b (o + tests l) (∑ a, capacity (batch G) tag ε (R₀ a))
      ((Fintype.card K:ℝ) * batch G * ω) ≤
    netCost Z.testPrice b' (o' + tests l') (∑ a, capacity (batch G) tag ε (R₀ a ++ R))
      ((Fintype.card K:ℝ) * batch G * ω) + loss G n C B η ε +
    κ * ((o + tests l).fee / v.place.weight) / ((Fintype.card K:ℝ) * batch G * ω) + δ := by
  obtain ⟨S⟩ := Erdos366.FreshGate.supply E
  refine ⟨S, ?_⟩
  intro δ hd
  have h := paired_cold S hκ hb ho hb' ho' he hn hw hB pos pairs
  let U := (Fintype.card K:ℝ) * batch G * ω
  let u := ∑ a, capacity (batch G) tag ε (R₀ a)
  let u' := ∑ a, capacity (batch G) tag ε (R₀ a ++ R)
  let p := κ * ((o + tests l).fee / v.place.weight) / U
  let g := loss G n C B η ε
  by_contra bad
  have reverse := S.C_transfer'.le
    ((((net_aff b' (o' + tests l') u' U).add (.const g)).add (.const p)).add (.const δ))
    (net_aff b (o + tests l) u U) (fun Z => le_of_not_ge fun e => bad ⟨Z.val,Z.property,e⟩)
  exact (not_lt_of_ge reverse) (lt_of_le_of_lt h (lt_add_of_pos_right _ hd))

end
end Erdos366.BillIdentity
