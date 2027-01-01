import CR11Final
namespace Erdos366.TwoCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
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
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
open Erdos366.BillIdentity
open Erdos366.RawPacket Erdos366.ImageGate
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
variable {β K X Y : Type} [Fintype β] {G : ℕ} {tag : β → Sector} {c : β → ℝ} {ε : ℝ}
    {A : Env X} {B : Env Y} {R₀ : K → List (Entry β E)} {R : List (Entry β E)}

/-- The arithmetic data prior to choosing any laboratory. The coordinates
and the actual LeafData below are generated from the same finite input. -/
structure Leaves (E : Type) [Field E] [NumberField E] (G : ℕ)
    {β X : Type} [Fintype β] (tag : β → Sector) (A : Env X) where
  M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)
  L : β → Set (Fin (batch G) → 𝓞 E)
  [fin : ∀ l, Fintype ↥(L l)]
  [ne : ∀ l, Nonempty ↥(L l)]
  a : β → ℝ
  hm : ∀ n i j (σ : E →+* ℂ), ‖σ (M n i j)‖ ≤ Real.exp (3*(Real.log G)^3)
  ha : ∀ n, 0 ≤ a n
  hl : ∀ n (b : ↥(L n)) j (σ : E →+* ℂ), ‖σ (b.val j)‖ ≤ Real.exp (a n)
  f : X → Code L
  loc : A.Local (background (fun n => ↥(L n)) tag) f

variable [Finite X] [Nonempty X]

def Leaves.data (d : Leaves E G tag A) (L : ScaledModel v κ) :
    LeafData E G tag (Ctx.base L.series (fun _ => A)) where
  M := d.M
  L := d.L
  fin := d.fin
  ne := d.ne
  a := d.a
  hm := d.hm
  ha := d.ha
  hl := d.hl
  f := fun _ => d.f
  loc := .of_forall fun _ => d.loc
  zero := (Ctx.assigns_base L.series (fun _ => A)).2.map (fun _ => d.f)

variable {j : Y → X}
omit [Finite X] [Nonempty X] in
theorem Leaves.typed (d : Leaves E G tag A) (l : β) (k : Fin (batch G)) :
    A.Typed (tag l) (fun x => (d.f x l).val k) := by
  intro x y h
  exact congrArg (fun a : ↥(d.L l) => a.val k) (d.loc h l le_rfl)

def plan (ds : K → Leaves E G tag A) (hj : B.Local A j)
    (pos : ∀ l, 0 < c l) (width : ∀ a, ∀ z ∈ expand (batch G) (R₀ a ++ R),
      c z.1.leaf * z.1.lo * Real.exp (-ε) < c z.1.leaf * z.1.hi * Real.exp ε) :
    Plan B G tag c ε R₀ R where
  coord a l y := ((ds a).f (j y) l).val
  typed a l k := ((ds a).typed l k).comp hj
  pos := pos
  width := width

theorem fixed_schedule (ds : K → Leaves E G tag A) (hj : B.Local A j)
    (pos : ∀ l, 0 < c l) (width : ∀ a, ∀ z ∈ expand (batch G) (R₀ a ++ R),
      c z.1.leaf * z.1.lo * Real.exp (-ε) < c z.1.leaf * z.1.hi * Real.exp ε)
    (L : ScaledModel v κ) (order : List K) :
    (schedule L (fun a => (ds a).data L) c ε R₀ R order).map
      (Erdos366.ReadingGate.along (fun _ => j)) =
      askAt L ((plan ds hj pos width).marks order) (fun _ => id) :=
  schedule_eq L (plan ds hj pos width) (fun a => (ds a).data L) order
    (fun _ => j) (fun _ => id) (fun _ _ _ _ _ _ => rfl)

end
end Erdos366.TwoCuts
