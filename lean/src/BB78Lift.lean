import BB78Word


namespace Erdos366.GateHeat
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
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval
open Erdos366.GuardShift
open Erdos366.MatchCarry
variable {α β V : Type} {u : Ultrafilter α} {T : Series u} [Fintype β] [Fintype V]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {tag : β → Sector} {d : β → V → ℕ}
    {B K x : ℝ}
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
  {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
  {l : β} {v : V} {c : β → ℝ} {n : β → ℕ} {δ : Type} {r : Tree β δ}
  {f : ∀ l i, Words k (d l) → G i} {e : ∀ i, P i → ∀ l, Words k (d l)}
  {m : δ → ∀ i, G i →+ G i →+ G i} {I : Sector} {z : ∀ i, P i → G i}

def Lifts (f : ∀ l i, Words k (d l) → G i) (v : V) (n : β → ℕ) :=
  ∀ l, ∀ j : n l < d l v, ∃ g : ∀ i, k v → G i, ∀ i y, f l i y = g i (y v ⟨n l,j⟩)

def feed (f : ∀ l i, Words k (d l) → G i) (e : ∀ i, P i → ∀ l, Words k (d l)) :
    β → ∀ i, P i → G i := fun l i p => f l i (e i p l)

def temperatures (c : β → ℝ) (n : β → ℕ) (x K B : ℝ) (l : β) :=
  |x| + MatchCarry.raised x K B (c l) (n l)

theorem word_tap (ext : (warm T tag k d |x| x).Ext Γ e) (hx : 0 ≤ x)
    (hc : 0 < c l) (hk : 0 < K) (hb : K ≤ B)
    (hd : ∀ i u, (d i u:ℝ) ≤ B) (hlen : (d l v:ℝ) = c l*K) (one : Lifts f v n) :
    (canonical Γ).Has (Probe.tap (up (temperatures c n x K B l)) : Probe T (tag l) G)
      (port Γ (feed f e l)) := by
  let g : ∀ i, (∀ l, Words k (d l)) → G i := fun i y => f l i (y l)
  have ty : (warm T tag k d |x| x).Typed (tag l) g := by
    refine .of_forall fun i y y' h => ?_
    exact congrArg (f l i) (funext fun v => funext fun j => h l v j le_rfl)
  have a : (warm T tag k d |x| x).At (fun _ => up (temperatures c n x K B l)) g := by
    unfold warm
    rw [Ctx.at_shift]
    have eq : (fun _ : α => up (temperatures c n x K B l)) - (fun _ => up |x|) =
        fun _ => up (MatchCarry.raised x K B (c l) (n l)) := by
      funext i
      simp [temperatures,up_add]
    rw [eq]
    exact word_at T tag hx hc hk hb hd hlen (one l)
  exact World.has_tap.mpr ⟨Internal.World.generic_typed (Γ := Γ) (x := feed f e l) (ty.ext ext),
    reflect_tap.mpr (a.ext ext)⟩

end
end Erdos366.GateHeat
