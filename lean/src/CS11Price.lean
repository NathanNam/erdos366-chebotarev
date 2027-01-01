import CS11Code
import CS11Tree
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
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {b : Family X} {e : ℝ}

def actual (L : ScaledModel v κ) (A : Env X) (b : Family X) :=
  (Ctx.base L.series (fun _ => A)).more (fun i => b (L.series.lab i))

theorem actual_body (L : ScaledModel v κ) (A : Env X) (h : HasFloor b) (i : L.ι) :
    (actual L A b).b i = b (L.series.lab i) := by
  change tap _ 0 id + b _ = b _
  rw [add_comm]
  exact (h _).eq

variable {Z : Type} [AddCommGroup Z] {J : Sector} {z : X → Z}

/-- Both the background and each list of observation tables are fixed
before the place, scale, laboratory and subsequent marks are supplied. -/
def Prices (E : Type) [Field E] [NumberField E] (A : Env X)
    (b : Family X) (J : Sector) (z : X → Z) (e : ℝ) : Prop :=
  ∃ B : Test E A, B.Taps ∧
  ∀ {Λ : Type} {V : Λ → Type} [∀ w, AddCommGroup (V w)]
    (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ),
    ∃ codes : ∀ w, Table E A J (g w ∘ z), (tapList codes d l).Taps ∧
    ∀ {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ) (m : List (Mark E A)),
      |Asymptotic.st (mixed L (actual L A b) g d l (fun _ => z)
        (askAt L m (fun _ => id))) - labBill L B (tapList codes d l) m| ≤ e

theorem Account.prices (h : Account A b e) (E : Type) [Field E] [NumberField E]
    (hz : A.Typed J z) : Prices E A b J z e := by
  obtain ⟨B,c,taps,q⟩ := h.code E
  refine ⟨B,taps,?_⟩
  intro Λ V _ g d l
  let codes : ∀ w, Table E A J (g w ∘ z) := fun w =>
    Classical.choice (table_exists E (hz.post (g w)))
  refine ⟨codes,taps_list codes d l,?_⟩
  intro v κ L m
  obtain ⟨r,s⟩ := q L
  exact body_mixed r (s _ rfl (fun _ => holds_tap)) le_rfl codes g d l (fun _ => z)
    (fun _ _ _ _ _ => Iff.rfl) m

end
end Erdos366.TwoCuts
