import BB78Slots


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
variable {G : α → Type} {l : β} {v : V} {f : ∀ i, Words k (d l) → G i} {c : ℝ} {n : ℕ}

theorem high_floor (hx : 0 ≤ x) (hc : 0 < c) (hk : 0 < K) (hb : 0 < B)
    (hn : c*K ≤ n) : nominal x K c n ≤ -x+x/B := by
  apply le_trans (b := -x)
  · apply (div_le_iff₀ hc).mpr
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hk).mpr hn) hx]
  · exact le_add_of_nonneg_right (div_nonneg hx hb.le)

omit [Fintype β] [Fintype V] in
theorem slot_nominal (j : Fin (d l v)) (hc : 0 < c) (hk : 0 < K)
    (hlen : (d l v:ℝ) = c*K) (x : ℝ) : level j x = nominal x K c j.val := by
  unfold level nominal
  rw [hlen]
  field_simp

/-- Past the independent range the lift can depend on the entire word of
this leaf, including the digits at all other places. -/
theorem word_at (T : Series u) (tag : β → Sector) (hx : 0 ≤ x)
    (hc : 0 < c) (hk : 0 < K) (hb : K ≤ B)
    (hd : ∀ i u, (d i u:ℝ) ≤ B) (hlen : (d l v:ℝ) = c*K)
    (one : ∀ e : n < d l v, ∃ g : ∀ i, k v → G i, ∀ i y, f i y = g i (y v ⟨n,e⟩)) :
    (motion T tag k d x).At (X := G) (fun _ => up (raised x K B c n))
      (fun i y => f i (y l)) := by
  have floor : (motion T tag k d x).At (X := G) (fun _ => up (-x+x/B))
      (fun i y => f i (y l)) :=
    (table_floor T tag k hx hd).map (Y := G) (fun i y => f i (y l))
  unfold MatchCarry.raised
  by_cases e : n < d l v
  · rcases le_total (nominal x K c n) (-x+x/B) with low|hi
    · rw [max_eq_right low]
      exact floor
    rw [max_eq_left hi]
    obtain ⟨g,h⟩ := one e
    have a := slot_at T tag k d x l v ⟨n,e⟩
    rw [slot_nominal _ hc hk hlen] at a
    simp_rw [h]
    exact a.map g
  · have u : c*K ≤ n := hlen.ge.trans (Nat.cast_le.mpr (le_of_not_gt e))
    rw [max_eq_right (high_floor hx hc hk (hk.trans_le hb) u)]
    exact floor

end
end Erdos366.GateHeat
