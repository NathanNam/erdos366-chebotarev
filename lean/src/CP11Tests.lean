import CommonCost
import BM78List

namespace Erdos366.ReturnGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice
open Erdos366.Literal Erdos366.Projection Erdos366.DualGate Erdos366.ReadingGate
open Erdos366.RegisterGate Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate Erdos366.LinearGate
open Erdos366.JointCost
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
  {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
  [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
  {Λ X : Type} [AddCommGroup X] {A : Λ → Type} [∀ l, AddCommGroup (A l)]

/-- A bound that holds in every extension is also valid after any prefix. -/
theorem suffix (Γ : Ctx T P) (a b : List (Request T P)) (r : ℝ)
    (h : ∀ {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Δ : Ctx T D) (j : ∀ i, D i → P i), Γ.Ext Δ j →
        sequential b Δ j ≤ Asymptotic.const u r) :
    sequential (a ++ b) Γ (fun _ => id) ≤ sequential a Γ (fun _ => id) + Asymptotic.const u r := by
  have z : sequential (a ++ b) Γ (fun _ => id) ≤
      sequential (a ++ []) Γ (fun _ => id) + Asymptotic.const u r := by
    apply prefix_le
    intro D _ _ Δ j e
    rw [sequential,zero_add]
    exact h Δ j e
  rwa [List.append_nil] at z

omit [AddCommGroup X] in
/-- The full table of values supplies a single tap of the literal tuple. -/
theorem table_price (I : Sector) (Γ : Ctx T P) (x : ∀ i, P i → X)
    (ty : Γ.Typed I (X := fun _ => X) x) (zero : Γ.At (X := fun _ => X) 0 x)
    {B : Set X} (fb : B.Finite) (mem : ∀ i a, x i a ∈ B)
    {H : ℝ} (hh : 0 ≤ H) :
    (raise Γ H x).price - Γ.price ≤
      Asymptotic.const u (I.width (fun _ => H) * Real.log B.ncard) := by
  let _ := fb.to_subtype
  let y : ∀ i, P i → B := fun i a => ⟨x i a,mem i a⟩
  obtain ⟨i,_⟩ := (Filter.Eventually.of_forall (f := (u : Filter α)) fun _ => True.intro).exists
  let _ : Nonempty B := ⟨y i (Classical.choice inferInstance)⟩
  have ass : Γ.Assigns (X := fun _ => B) (fun _ => Env.atom I B) y := by
    refine ⟨ty.mono (fun j hj => Env.local_atom.mpr ?_),zero.of_factors ?_⟩
    · exact fun _ _ e => Subtype.ext (hj e)
    · exact .of_forall fun _ _ _ e => Subtype.ext e
  have b := raise_bound (I := I) (z := (Subtype.val : B → X)) Env.typed_atom ass hh
  rw [unitCost,Subtype.range_val] at b
  exact b

/-- Uniform over the length of the test list and the maps, including
literal maps. The same full output tuple is read once at the upper depth. -/
theorem whole_tests (I : Sector) (Γ : Ctx T P) (x : ∀ i, P i → X)
    (ty : Γ.Typed I (X := fun _ => X) x) (zero : Γ.At (X := fun _ => X) 0 x)
    {B : Set X} (fb : B.Finite) (mem : ∀ i a, x i a ∈ B)
    (g : ∀ l, X →+ A l) (ok : ∀ l, Admits (A l))
    (d : Λ → ℝ) {H : ℝ} (hh : 0 ≤ H) (hd : ∀ l, d l ≤ H) (l : List Λ)
    (a : List (Request T P)) (r : ℝ)
    (cap : ∀ {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Δ : Ctx T D) (j : ∀ i, D i → P i), Γ.Ext Δ j →
        sequential a Δ j ≤ Asymptotic.const u r) :
    let price := billOf T (A := fun w _ => A w) (fun w _ => g w) d
      (l.map Sum.inr ++ a.map Sum.inl) Γ (fun _ => id) x
    0 ≤ price ∧ price ≤ Asymptotic.const u
      (I.width (fun _ => H) * Real.log B.ncard + r) := by
  intro price
  obtain ⟨q,bill,see⟩ := represent I Γ g ok x d hd l
  have h : Seen q (raise Γ H x) (fun _ => id) := by
    apply (see _ _).mpr
    intro k _
    have cold := (raise_at Γ H x).cool (t := fun _ => up (d k))
      (.of_forall fun _ s => by simpa only [temp_up] using hd k)
    exact cold.map (fun _ => g k)
  have all := Erdos366.SupplyGate.list_cost (raise_ext Γ H x) rfl q h
  unfold price
  rw [bill,map_add]
  refine ⟨?_,(suffix Γ q a r cap).trans (add_le_add (all.trans
    (table_price I Γ x ty zero fb mem hh)) le_rfl)⟩
  simpa only [List.nil_append,sequential] using append_lower [] (q ++ a) Γ (fun _ => id)

end
end Erdos366.ReturnGate
