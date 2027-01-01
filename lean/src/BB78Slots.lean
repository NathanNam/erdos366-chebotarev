import BA78Endpoint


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

/-- Every independent place and position in the same input context. -/
theorem slot_at (T : Series u) (tag : β → Sector) (k : V → Type) [∀ v, Fintype (k v)]
    [∀ v, Nonempty (k v)] (d : β → V → ℕ) (x : ℝ) (l : β) (v : V) (a : Fin (d l v)) :
    (motion T tag k d x).At (X := fun _ => k v) (fun _ => up (level a x))
      (fun _ y => y l v a) := by
  let A (n : β) (v : V) (j : Fin (d n v)) := single T (tag n) (k v) (level j x)
  let D (n : β) (v : V) := Ctx.pi (C := fun (_ : Fin (d n v)) _ => k v) (A n v)
  let E (n : β) := Ctx.pi (C := fun v _ => Fin (d n v) → k v) (D n)
  have h : (A l v a).At (X := fun _ => k v) (fun _ => up (level a x)) (fun _ => id) :=
    Ctx.at_body (.of_forall fun _ => by simp [A,single])
  exact ((h.ext (pi_ext (C := fun (_ : Fin (d l v)) _ => k v) (A l v) a)).ext
    (pi_ext (C := fun v _ => Fin (d l v) → k v) (D l) v)).ext
    (pi_ext (C := fun n _ => Words k (d n)) E l)

theorem slot_lower {m : ℕ} (hx : 0 ≤ x) (hm : (m:ℝ) ≤ B) (a : Fin m) :
    -x+x/B ≤ level a x := by
  have ha : (a.val:ℝ)+1 ≤ m := by exact_mod_cast a.isLt
  have hp : (0:ℝ) < m := by linarith [(Nat.cast_nonneg (α := ℝ) a.val)]
  have he := div_le_div_of_nonneg_left hx hp hm
  refine le_trans (add_le_add_right he (-x)) ?_
  unfold level
  rw [le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [mul_le_mul_of_nonneg_right ha hx]

theorem table_floor (T : Series u) (tag : β → Sector) (k : V → Type) [∀ v, Fintype (k v)]
    [∀ v, Nonempty (k v)] (hx : 0 ≤ x) (hd : ∀ l v, (d l v:ℝ) ≤ B) :
    (motion T tag k d x).At (X := fun _ => ∀ l, Words k (d l))
      (fun _ => up (-x+x/B)) (fun _ => id) := by
  refine (Ctx.at_pi (X := fun l _ => Words k (d l))).mpr fun l =>
    (Ctx.at_pi (X := fun v _ => Fin (d l v) → k v)).mpr fun v =>
      (Ctx.at_pi (X := fun (_ : Fin (d l v)) _ => k v)).mpr fun a => ?_
  exact (slot_at T tag k d x l v a).cool
    (.of_forall fun _ _ => by simpa only [temp_up] using slot_lower hx (hd l v) a)

end
end Erdos366.GateHeat
