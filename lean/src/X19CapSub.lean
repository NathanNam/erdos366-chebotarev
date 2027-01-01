import X19ModO

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Drop

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
    [∀ i, Finite (Y i)] [∀ i, CommRing (Y i)]

/-- A map preserving the top capacity preserves the capacity of every
intermediate probe after translating both endpoints to a common floor. -/
theorem cap_below (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) (hp : (P.pull f).cap = P.cap)
    (b : Plane) (Q : Probe L I Y) (hl : Probe.tap b ≤ Q) (hu : Q ≤ P.raw.shift b) :
    (Q.pull b f).cap b = Q.cap b := by
  have e : (Q.shift (-b)).shift b = Q := by
    rw [Probe.shift_shift,neg_add_cancel,Probe.shift_zero]
  have h₁ : Probe.tap 0 ≤ Q.shift (-b) := by
    apply (Probe.shift_le_shift_iff (a := b)).mp
    rw [Probe.shift_tap,zero_add,e]
    exact hl
  have h₂ : Q.shift (-b) ≤ P.raw := by
    apply (Probe.shift_le_shift_iff (a := b)).mp
    rw [e]
    exact hu
  let G : BProbe L I Y := ⟨Q.shift (-b),h₁,BProbe.bd_of_le h₂⟩
  have hc := BProbe.cap_pull_sub f (show G ≤ P from h₂) hp
  have eq : G.raw.shift b = Q := e
  rw [← eq,pull_shift_zero,Probe.cap,Probe.cap,Probe.len_shift,Probe.len_shift,
    add_sub_cancel_right,add_sub_cancel_right,← BProbe.raw_pull,
    ← BProbe.scale_cap,← BProbe.scale_cap,hc]

/-- Taking copies and restricting each coordinate separately commute. -/
theorem copies_pull (r : Type) [Fintype r] (P : BProbe L I Y) (f : ∀ i, X i →+ Y i)
    (g : ∀ i, V r X i →+ V r Y i) (hg : ∀ i y j, g i y j = f i (y j)) :
    (copies r P).pull g = copies r (P.pull f) := by
  refine BProbe.eq_semantic fun W y hy => ?_
  rw [BProbe.has_pull,and_iff_right hy]
  change W.Has (Probe.pi (fun _ : r => P.raw)) _ ↔
    W.Has (Probe.pi (fun _ : r => (P.pull f).raw)) y
  rw [World.has_pi,World.has_pi]
  refine forall_congr' fun j => ?_
  rw [BProbe.has_pull,and_iff_right (BProbe.tap_map hy (fun _ v => v j))]
  exact iff_of_eq (congrArg (W.Has P.raw) (funext fun i => funext fun w => hg i (y i w) j))

end
end Erdos366.Diagonal
