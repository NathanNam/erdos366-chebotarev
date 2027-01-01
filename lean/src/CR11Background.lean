import CR11List
namespace Erdos366.FixedTaps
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
open Erdos366.BillIdentity WindowPrice
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
variable {X : Type} {A : Env X} {Λ : Type} {Y : Λ → Type} {I : Λ → Sector}
    {f : ∀ w, X → Y w} {Z : Type} [AddCommGroup Z]
    {V : Λ → Type} [∀ w, AddCommGroup (V w)]
variable [Finite X] [Nonempty X]

/-- The background is tested on its canonical representative. -/
def baseAfter (L : ScaledModel v κ) (B : Test E A) :=
  (Ctx.base L.series (fun _ => A)).request (Internal.Read.rep (B.read L)) (fun _ => id)

theorem base_assign (L : ScaledModel v κ) (B : Test E A) :
    (baseAfter L B).Assigns (fun _ => A) (fun _ => Prod.fst) :=
  (Ctx.assigns_base L.series (fun _ => A)).ext
    (Ctx.request_ext _ (Internal.Read.rep (B.read L)) (fun _ => id))

theorem base_eval (L : ScaledModel v κ) (B H : Test E A) :
    (baseAfter L B).eval (H.read L) (fun _ => Prod.fst) =
    ((B+H).read L).cost - (B.read L).cost := by
  rw [Test.read_add]
  exact eq_sub_of_add_eq' (Ctx.eval_sup (Ctx.assigns_base L.series (fun _ => A))
    (B.read L) (H.read L)).symm

/-- The actual mixed bill, including all taps and all seed deductions.
The signal can live on a context that varies with the lab. -/
def mixed (L : ScaledModel v κ) {Q : L.ι → Type}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Γ : Ctx L.series Q) (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ)
    (y : ∀ i, Q i → Z) (r : List (Request L.series Q)) :=
  billOf L.series (A := fun w _ => V w) (fun w _ => g w) d
      (l.map Sum.inr ++ r.map Sum.inl) Γ (fun _ => id) y

def askAt (L : ScaledModel v κ) {Q : L.ι → Type} (m : List (Mark E A))
    (j : ∀ i, Q i → X) : List (Request L.series Q) :=
  (m.map fun a => a.ask L).map (Erdos366.ReadingGate.along j)

theorem mixed_eval (L : ScaledModel v κ) {Q : L.ι → Type}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Γ : Ctx L.series Q) (j : ∀ i, Q i → X) (hj : Γ.Assigns (fun _ => A) j)
    (c : ∀ w, Table E A (I w) (f w)) (g : ∀ w, Z →+ V w)
    (d : Λ → ℝ) (l : List Λ) (y : ∀ i, Q i → Z) (matchTap : SameOn L f l j g y)
    (m : List (Mark E A)) :
    mixed L Γ g d l y (askAt L m j) =
    Γ.eval ((tapList c d l + tests m).read L) j := by
  rw [Test.read_add, list_read]
  exact (list_eval L Γ j hj c g d l y matchTap _).symm

/-- No cost hypothesis. The tap values may be different in each
laboratory provided their equality partitions are the fixed ones. -/
theorem fixed_bill (L : ScaledModel v κ) (B : Test E A)
    (c : ∀ w, Table E A (I w) (f w)) (g : ∀ w, Z →+ V w)
    (d : Λ → ℝ) (l : List Λ)
    (y : ∀ i, (X × (Internal.Read.rep (B.read L)).P.Y i) → Z)
    (matchTap : SameOn L f l (fun _ => Prod.fst) g y)
    (m : List (Mark E A)) :
    Asymptotic.st (mixed L (baseAfter L B) g d l y (askAt L m (fun _ => Prod.fst))) =
      labBill L B (tapList c d l) m := by
  rw [mixed_eval L (baseAfter L B) (fun _ => Prod.fst) (base_assign L B) c g d l y
    matchTap m,base_eval,map_sub,lab_identity]
  rfl

end
end Erdos366.FixedTaps
