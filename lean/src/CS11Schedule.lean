import CS11Leaves
import CS11Price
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
variable {E : Type} [Field E] [NumberField E]
variable {β K X Y : Type} [Fintype β] {G : ℕ} {tag : β → Sector} {c : β → ℝ} {ε : ℝ}
    {A : Env X} {B : Env Y} {R₀ : K → List (Entry β E)} {R : List (Entry β E)}
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {j : Y → X}
    {Z : Type} [AddCommGroup Z] {J : Sector} {z : Y → Z} {b : Family Y} {e : ℝ}

/-- One comparison for all fixed schedules. No discrepancy is added
for pulling back the leaf readings along the projection of the layout. -/
theorem Prices.terminal_bound (prices : Prices E B b J z e) :
    ∃ T : Test E B, T.Taps ∧
    ∀ {Λ : Type} {V : Λ → Type} [∀ w, AddCommGroup (V w)]
      (g : ∀ w, Z →+ V w) (d : Λ → ℝ) (l : List Λ),
      ∃ codes : ∀ w, Table E B J (g w ∘ z), (tapList codes d l).Taps ∧
      ∀ (ds : K → Leaves E G tag A) (hj : B.Local A j)
        (pos : ∀ n, 0 < c n) (width : ∀ a, ∀ r ∈ expand (batch G) (R₀ a ++ R),
          c r.1.leaf * r.1.lo * Real.exp (-ε) < c r.1.leaf * r.1.hi * Real.exp ε)
        (order : List K) {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ),
        |Asymptotic.st (terminal L.series (V := fun w _ => V w) (fun w _ => g w) d
          ((l.map Sum.inr : List (Request L.series (fun _ => Y) ⊕ Λ)) ++
            ((schedule L (fun a => (ds a).data L) c ε R₀ R order).map
              (Erdos366.ReadingGate.along (fun _ => j))).map (Sum.inl (β := Λ)))
          (actual L B b) (fun _ => id) (fun _ => z) - (actual L B b).price -
          (order.map fun a => deductions L (batch G) tag c ε (R₀ a ++ R)).sum) -
          labBill L T (tapList codes d l) ((plan ds hj pos width).marks order)| ≤ e := by
  obtain ⟨T,taps,q⟩ := prices
  refine ⟨T,taps,?_⟩
  intro Λ V _ g d l
  obtain ⟨codes,obs,bill⟩ := q g d l
  refine ⟨codes,obs,?_⟩
  intro ds hj pos width order v κ L
  have h := bill L ((plan ds hj pos width).marks order)
  rw [← fixed_schedule ds hj pos width L order] at h
  unfold mixed at h
  rw [bill_identity,schedule_deductions] at h
  exact h

end
end Erdos366.TwoCuts
