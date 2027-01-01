import BF79Exchange
import BF79Padded
import BF79Deficit

namespace Erdos366.FreshGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.GateExpansion

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {g : Angle} {J : Sector} {d : ℝ} {n : ℕ} {F : Type} [Field F] [Finite F]
    {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx T Q} {l : ∀ i, Q i → (Bool × Fin n → F)}
    {y : ∀ i, Q i → Fin (2*n) → F} {b : Asymptotic u}

abbrev entry (T : Series u) (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F] :=
  Ctx.base T (fun _ => Segre.env g n F)

theorem fragment_bill (j : J ≤ g.all) (p : FreePath (entry T g n F) Δ l b)
    (f : Follows Δ g.all J (fun i => padded ∘ l i) y) (h : ℝ) :
    bill T g n F J h = Δ.inc (Raw.tap (fun _ => up h)) y := by
  let G : α → Type := fun _ => Fin (2*n) → F
  let A := fun _ : α => Segre.env g n F
  let x := fun _i : α => (padded (F := F) (n := n))
  have e : ∀ᶠ i in u, (A i).Typed g.all (x i) := .of_forall fun _ => Segre.typed _
  have fl := floor_pull (base_floor T A e) (extends_free p)
  rw [bill, padding T j, price_read _ _ _ _ e]
  exact (preserved p ⟨G,screen T g.all J G h,x⟩).symm.trans (exchange j fl f h)

theorem uniform (s : Segre.Saturated T) (fit : Fits d J g)
    {z : α → ℝ} (hz : Tendsto z (u : Filter α) atTop)
    (n : ℕ) (F : Type) [Field F] [Finite F] :
    ∃ (Q : α → Type) (_ : ∀ i, Finite (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Δ : Ctx T Q) (l : ∀ i, Q i → (Bool × Fin n → F)) (b : Asymptotic u)
      (y : ∀ i, Q i → Fin (2*n) → F),
      FreePath (entry T g n F) Δ l b ∧ Follows Δ g.all J (fun i => padded ∘ l i) y ∧
      ∀ h : ℝ, 0 ≤ h → Account J.mass h (Real.log (Nat.card F)) (2*(n:ℝ)) d
        (Δ.inc (Raw.tap (fun _ => up h)) y) := by
  have fl := base_floor T (fun _ => Segre.env g n F) (x := fun _ => padded)
    (I := g.all) (.of_forall fun _ => Segre.typed _)
  obtain ⟨Q,qf,qn,Δ,l,b,y,p,f⟩ := attach_one hz fit.inside fl
  refine ⟨Q,qf,qn,Δ,l,b,y,p,f,fun h hh => ?_⟩
  rw [← fragment_bill fit.inside p f]
  exact deficit s fit n F hh

end
end Erdos366.FreshGate
