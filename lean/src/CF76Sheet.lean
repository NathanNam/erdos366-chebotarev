import CF76Bill
namespace Erdos366.DualGate
open Erdos366.OmitGate
open Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowAngles Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.FiniteShadow Erdos366.MomentProof
open Erdos366.BillGate
set_option maxRecDepth 7000
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
variable {Λ X : Type} [AddCommGroup X] {A : Λ → α → Type} [∀ l i, AddCommGroup (A l i)]
    {Y : α → Type} {h : ℝ}

variable {B : Λ → α → Type} [∀ l i, Finite (B l i)] [∀ l i, AddCommGroup (B l i)]
    {K : α → Type} [∀ i, AddCommGroup (K i)]
    {g : ∀ l i, X →+ A l i} {w : ∀ l i, K i →+ B l i}
    {x : ∀ i, Q i → X} {y : ∀ i, Q i → K i}

def sheet (T : Series u) (J : Sector) (w : ∀ l i, K i →+ B l i) (a : Λ → ℝ)
    (ha : ∀ l, a l ≤ h) (q : List (Request T P ⊕ Λ)) : Schedule T P K J h :=
  q.map (Sum.map id (fun l => tapTest T J (w l) (ha l)))

def SameFibres (g : ∀ l i, X →+ A l i) (w : ∀ l i, K i →+ B l i)
    (x : ∀ i, Q i → X) (y : ∀ i, Q i → K i) : Prop :=
  ∀ l i c d, g l i (x i c) = g l i (x i d) ↔ w l i (y i c) = w l i (y i d)

omit [∀ l i, Finite (B l i)] in
theorem tap_change (Δ : Ctx T Q) (hf : SameFibres g w x y) (a : ℝ) (l : Λ) :
    plusTap Δ a (U := A l) (fun i => g l i ∘ x i) =
    plusTap Δ a (U := B l) (fun i => w l i ∘ y i) := by
  apply congrArg Δ.more
  funext i
  exact le_antisymm (Body.tap_mono _ _ (fun c d e => (hf l i c d).mpr e))
    (Body.tap_mono _ _ (fun c d e => (hf l i c d).mp e))

/- Compare all remaining bills after a head request. The pullback for
an old request includes its extra variables, with their original law. -/
omit [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] in
theorem sheet_price (J : Sector) (a : Λ → ℝ) (ha : ∀ l, a l ≤ h)
    (q : List (Request T P ⊕ Λ)) (Δ : Ctx T Q) (j : ∀ i, Q i → P i)
    (hf : SameFibres g w x y) :
    billOf T g a q Δ j x = joint (sheet T J w a ha q) Δ j y := by
  induction q generalizing Q with
  | nil => rfl
  | cons b q ih =>
    cases b with
    | inl b =>
      rw [billOf]
      have tail := ih (x := fun i => x i ∘ Prod.fst) (y := fun i => y i ∘ Prod.fst)
        (Δ.att b.probe (fun i => b.port i ∘ j i)) (fun i => j i ∘ Prod.fst)
        (fun l i c d => hf l i c.1 d.1)
      rw [tail]
      unfold joint sheet
      rw [List.map_cons,List.map_cons,sequential]
      exact congrArg (_ + ·) (reindex_joint (sheet T J w a ha q) j y
        (Δ.att b.probe (fun i => b.port i ∘ j i)) (fun _ => Prod.fst)).symm
    | inr l =>
      rw [billOf]
      rw [tap_change Δ hf,ih _ j hf]
      unfold joint sheet
      rw [List.map_cons,List.map_cons,sequential]
      apply congrArg₂ (· + ·)
      · exact (Ctx.inc_tap (X := B l) Δ (fun _ => up (a l)) (fun i => w l i ∘ y i)).symm
      · exact (Erdos366.Literal.iso_list ((sheet T J w a ha q).map (sendRequest T j y))
          (tap_iso Δ (a l) (U := B l) (fun i => w l i ∘ y i)) (fun _ => id)).symm

end
end Erdos366.DualGate
