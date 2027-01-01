import CR11Base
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

def tapList (c : ∀ w, Table E A (I w) (f w)) (d : Λ → ℝ) (l : List Λ) : Test E A :=
  (l.map fun w => (c w).test (d w)).sum

theorem taps_list (c : ∀ w, Table E A (I w) (f w)) (d : Λ → ℝ) (l : List Λ) :
    (tapList c d l).Taps := by
  induction l with
  | nil => exact Test.all_zero _
  | cons w l ih => exact (Test.all_add _ _ _).mpr ⟨(c w).taps _,ih⟩

/-- The fixed observers need only distinguish the same pairs as the
actual outputs, separately at each position used in the test. -/
def SameOn (L : ScaledModel v κ) {Q : L.ι → Type}
    (f : ∀ w, X → Y w) (l : List Λ) (j : ∀ i, Q i → X)
    (g : ∀ w, Z →+ V w) (y : ∀ i, Q i → Z) : Prop :=
  ∀ w ∈ l, ∀ i (a b : Q i),
    f w (j i a) = f w (j i b) ↔ g w (y i a) = g w (y i b)

theorem suffix_only (L : ScaledModel v κ) {P Q : L.ι → Type}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Γ : Ctx L.series Q) (j : ∀ i, Q i → P i)
    (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (y : ∀ i, Q i → Z)
    (r : List (Request L.series P)) :
    billOf L.series (A := fun w _ => V w) (fun w _ => g w) d
      (r.map Sum.inl) Γ j y = sequential r Γ j := by
  induction r generalizing Q with
  | nil => rfl
  | cons a r ih =>
    rw [List.map_cons,billOf,sequential]
    exact congrArg (_ + ·) (ih _ _ _)

variable [Finite X] [Nonempty X]

/-- Read the fixed upstream tap list and an arbitrary simultaneous
suffix on an assignment. Realization of the leading tap in the context
including all previous taps lets us retain the entire suffix. -/
theorem list_eval (L : ScaledModel v κ) {Q : L.ι → Type}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    (Γ : Ctx L.series Q) (j : ∀ i, Q i → X) (hj : Γ.Assigns (fun _ => A) j)
    (c : ∀ w, Table E A (I w) (f w)) (g : ∀ w, Z →+ V w)
    (d : Λ → ℝ) (l : List Λ) (y : ∀ i, Q i → Z) (matchTap : SameOn L f l j g y)
    (r : List (Request L.series (fun _ => X))) :
    Γ.eval ((tapList c d l).read L ⊔ readList (fun _ => A) r) j =
    billOf L.series (A := fun w _ => V w) (fun w _ => g w) d
      (l.map Sum.inr ++ (r.map (Erdos366.ReadingGate.along j)).map Sum.inl)
      Γ (fun _ => id) y := by
  induction l generalizing Γ with
  | nil =>
    have h0 : (⊥ : Read L.series (fun _ => A)) ⊔ readList (fun _ => A) r = readList (fun _ => A) r := by simp
    rw [tapList,List.map_nil,List.sum_nil,Test.read_zero,List.map_nil,List.nil_append,
      suffix_only,read_along]
    exact (congrArg (fun s : Read L.series (fun _ => A) => Γ.eval s j) h0).trans
      (read_sequential hj r)
  | cons w l ih =>
    let b := fun i => Body.tap (L.series.lab i) (up (d w)) (f w)
    let b' := fun i => Body.tap (L.series.lab i) (up (d w)) (g w ∘ y i)
    have hb : (fun i => (b i).comap (j i)) = b' := by
      funext i
      dsimp only [b,b']
      rw [Body.comap_tap]
      have h := matchTap w List.mem_cons_self i
      exact le_antisymm (Body.tap_mono _ _ fun _ _ e => (h _ _).mpr e)
        (Body.tap_mono _ _ fun _ _ e => (h _ _).mp e)
    have ht : Internal.Read.Realizes (((c w).test (d w)).read L) b :=
      (c w).realizes L (d w)
    have hw : tapList c d (w::l) = (c w).test (d w) + tapList c d l := rfl
    rw [hw,Test.read_add,List.map_cons,List.cons_append,billOf]
    refine Eq.trans (congrArg (fun s : Read L.series (fun _ => A) => Γ.eval s j)
      (sup_assoc (((c w).test (d w)).read L) ((tapList c d l).read L) (readList (fun _ => A) r))) ?_
    have he := ht.eval_sup hj ((tapList c d l).read L ⊔ readList (fun _ => A) r)
    rw [ht hj,hb] at he
    have hit := ih (Γ.more b') (hj.ext (Γ.more_ext b'))
      (fun a ha => matchTap a (List.mem_cons_of_mem _ ha))
    erw [hit] at he
    exact he

end
end Erdos366.FixedTaps
