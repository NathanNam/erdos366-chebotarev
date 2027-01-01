import N64Generators
import N64Pull

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {r s t : Type} [Fintype r] [Fintype s] [Fintype t]
variable {p : Nat.Primes} {z : Tilt p} {n : ℕ}
variable (B : Coeff u (prism p).A X) {F : BProbe L I X}
variable {U W : Submodule (Trunc p z n) (r → (Trunc p z n))}

variable {B} {a : ℝ} (H : Model B F z n a)
variable (hu : U.FG) (hw : W.FG)

def moved (H : Model B F z n a) (hu : U.FG) (b : Plane) : Probe L I (V r X) :=
  (cutBy H hu).raw.shift b

theorem raw_test (M : Matrix r s (prism p).A) (hm : LinearMap.range (redMatrix p z n M) = U)
    (Q : Probe L I (V r X)) :
    Q ≤ (cutBy H hu).raw ↔ Q ≤ (copies r F).raw ∧
      ∀ j, Q.pull 0 (column B (M.col j)) ≤ Probe.tap 0 := by
  constructor
  · intro h
    refine ⟨h.trans (BProbe.raw_mono (cut_le H hu)),fun j => ?_⟩
    have hk := ((cut_from_any H hu M hm _).mp le_rfl).2 j
    exact (Probe.pull_mono (column B (M.col j)) h).trans (by
      rw [← BProbe.raw_pull,hk,BProbe.raw_bot])
  · rintro ⟨hq,hk⟩
    let P : BProbe L I (V r X) :=
      ⟨Q ⊔ Probe.tap 0,le_sup_right,by
        obtain ⟨d,hd⟩ := (copies r F).bd
        exact ⟨d,(Probe.len_mono (sup_le hq (copies r F).floor)).trans hd⟩⟩
    have he : P ≤ cutBy H hu := by
      rw [cut_from_any H hu M hm]
      refine ⟨BProbe.raw_le.mp (sup_le hq (copies r F).floor),fun j => le_bot_iff.mp ?_⟩
      rw [← BProbe.raw_le,BProbe.raw_pull,BProbe.raw_bot]
      change (Q ⊔ Probe.tap 0).pull 0 _ ≤ _
      rw [Probe.pull_sup,Probe.pull_tap]
      exact sup_le (hk j) le_rfl
    exact (show Q ≤ P.raw from le_sup_left).trans (BProbe.raw_mono he)

theorem moved_test (b : Plane) (M : Matrix r s (prism p).A)
    (hm : LinearMap.range (redMatrix p z n M) = U) (Q : Probe L I (V r X)) :
    Q ≤ moved H hu b ↔ Q ≤ (copies r F).raw.shift b ∧
      ∀ j, Q.pull b (column B (M.col j)) ≤ Probe.tap b := by
  have test (G : Probe L I (V r X)) :
      G.shift b ≤ moved H hu b ↔ G.shift b ≤ (copies r F).raw.shift b ∧
      ∀ j, (G.shift b).pull b (column B (M.col j)) ≤ Probe.tap b := by
    rw [moved,Probe.shift_le_shift_iff,Probe.shift_le_shift_iff,raw_test H hu M hm]
    refine and_congr_right fun _ => forall_congr' fun j => ?_
    rw [pull_shift_zero]
    have ht : (Probe.tap 0 : Probe L I X).shift b = Probe.tap b := by
      rw [Probe.shift_tap,zero_add]
    rw [← ht,Probe.shift_le_shift_iff]
  simpa only [Probe.shift_shift,neg_add_cancel,Probe.shift_zero] using test (Q.shift (-b))

theorem moved_cap (b : Plane) :
    (moved H hu b).cap b = BProbe.scale u I (dlength p z n ((r → (Trunc p z n)) ⧸ U) * a) := by
  rw [moved,Probe.cap,Probe.len_shift,add_sub_cancel_right,← BProbe.scale_cap,cut_cost]

end
end Erdos366.Drop
