import X19CapSub

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}

variable {Z : ScaledModel v κ} {s : Set ℝ} {l d : ℕ} {x : ℝ}
    (B : Frame Z (l+1) d s) (I : Sector) (E : Type) [Field E] [NumberField E]
    (he : x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hi : Inside v.resPrime.val s)
include hi

theorem literal_top (m : ℕ) :
    ((copies (Fin m) (multi Z E (block B I he))).pull (literalVec Z E (l+1) m)).cap =
      (copies (Fin m) (multi Z E (block B I he))).cap := by
  let F := multi Z E (block B I he)
  have hs : (F.pull (overLit Z E (l+1))).cap = F.cap := by
    apply BProbe.scale_inj Z.U I
    rw [BProbe.scale_cap,BProbe.scale_cap]
    have ht := tensor_saturation E B I he hi
    rw [Probe.cap_zero,Probe.cap_zero] at ht
    exact ht
  rw [copies_pull (Fin m) F (overLit Z E (l+1)) (literalVec Z E (l+1) m)
      (fun _ _ _ => rfl),copies_cap,copies_cap,hs]

/-- Restriction to the literal domain preserves capacity throughout the
interval from the specified floor to the product of tensor masters. -/
theorem literal_cap {m : ℕ} (b : Plane)
    (Q : Probe Z.series I (V (Fin m) (tensorRing E (T Z (l+1)))))
    (hl : Probe.tap b ≤ Q)
    (hu : Q ≤ (copies (Fin m) (multi Z E (block B I he))).raw.shift b) :
    (Q.pull b (literalVec Z E (l+1) m)).cap b = Q.cap b :=
  cap_below _ _ (literal_top B I E he hi m) b Q hl hu

end
end Erdos366.Diagonal
