import BB78Minimum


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

variable {B J C I : Sector} {a b s t H : ℝ}
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
  {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
  {D E : α → Type}
  {x : W.Val D} {y : W.Val E} {z : W.Val G}

/-- An arbitrary floor is allowed on the rest of the ambient sector. -/
def Masked (W : World T) (I J : Sector) (H : ℝ) (z : W.Val G) :=
  ∃ d : ℝ, W.Has (Probe.mask J (up d) (up H) : Probe T I G) z

theorem from_plane (j : J ≤ I) {p : Plane} (x : W.Val G) (tx : W.Typed I x)
    (hx : W.At p x) (hp : ∀ r ∈ J, H ≤ temp r p) : Masked W I J H x := by
  obtain ⟨d,_,hd⟩ := Splice.dominate (-p) I
  have low : ∀ r ∈ I, temp r (up (-d)) ≤ temp r p := by
    intro r hr
    have h := hd r hr
    rw [temp_neg] at h
    rw [temp_up]
    linarith
  have e : W.Has (Probe.tap p : Probe T I G) x := World.has_tap.mpr ⟨tx,hx⟩
  exact ⟨-d,(e.mono (Probe.mask_le_tap j low)).mono
    (Probe.mask_mono j (by simpa only [temp_up] using hp))⟩

theorem fragment_heat (j : J ≤ I) {v : W.Val G}
    (h : Masked W I J H v) (k : Fragment W I J v z) : W.At (up H) z := by
  obtain ⟨d,u⟩ := h
  obtain ⟨e,w⟩ := k.2 H
  have a : W.Has (Probe.mask J (up (min d e)) (up H) : Probe T I G) v :=
    u.mono (both_lower j (fun _ _ => by simpa only [temp_up] using min_le_left d e)
      (fun _ _ => le_rfl))
  have b : W.Has (Probe.mask J (up (min d e)) (up H) : Probe T I G) (v-z) :=
    w.mono (both_lower j (fun _ _ => by simpa only [temp_up] using min_le_right d e)
      (fun _ _ => le_rfl))
  apply on_piece (a := up (min d e)) j k.1
  simpa only [sub_sub_cancel] using a.sub b

theorem mask_product (g : Between B J C) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (f : ∀ i, D i → E i → G i) (tx : W.Typed B x) (ty : W.Typed C y)
    (hx : W.At (up a) x) (hy : W.At (up b) y) :
    Masked W I J (heat B J C a b) (fun i w => f i (x i w) (y i w)) := by
  obtain ⟨p,hl,hr,hj⟩ := (certify g a b).2
  have h₁ : W.At p x := hx.cool_on tx (by simpa only [temp_up] using hl)
  have h₂ : W.At p y := hy.cool_on ty (by simpa only [temp_up] using hr)
  exact from_plane j _ ((tx.mono l).map₂ (ty.mono r) f) (h₁.map₂ h₂ f) hj

end
end Erdos366.GateHeat
