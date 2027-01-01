import CarryShift
import CarryRates

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

variable {M : ℕ} {T : Slots K M}

def NullBounds (T : Slots K M) : Prop :=
  ∃ η A B : ℝ, 0 < η ∧ 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (X : ℝ), 192 ≤ X → ∀ H : Mesh, H.z 0 = 1 → H.z H.N = X →
    ∀ d : Pulse M, H.Step (T.wave d X) →
      (∀ d' : Pulse M, H.Step (T.wave d' X) →
        |pol H (T.wave d X) (T.wave d' X)| ≤
          (Module.finrank ℚ K * A) * jointRate X) ∧
      (∀ s : Aut K → ℝ → Prop, grid.Step (bit s) → H.Step (bit s) →
        |pol H (T.wave d X) (bit s)| ≤
          (Module.finrank ℚ K * B) * fixedRate η X)

def NullPairs (T : Slots K M) : Prop :=
  ∀ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop →
    (∀ n, 192 ≤ X n) → (∀ n, (D n).z 0 = 1) → (∀ n, (D n).z (D n).N = X n) →
    ∀ d : Pulse M, (∀ n, (D n).Step (T.wave d (X n))) →
      (∀ d' : Pulse M, (∀ n, (D n).Step (T.wave d' (X n))) →
        Tendsto (fun n => pol (D n) (T.wave d (X n)) (T.wave d' (X n))) atTop (𝓝 0)) ∧
      (∀ s : Aut K → ℝ → Prop, grid.Step (bit s) → (∀ n, (D n).Step (bit s)) →
        Tendsto (fun n => pol (D n) (T.wave d (X n)) (bit s)) atTop (𝓝 0))

theorem bounds_pairs (h : NullBounds T) : NullPairs T := by
  obtain ⟨η,A,B,hη,_,_,hh⟩ := h
  intro X D hx hX h0 h1 d hd
  have hv (n : ℕ) := hh (X n) (hX n) (D n) (h0 n) (h1 n) d (hd n)
  constructor
  · intro d' hd'
    exact decay hx (C:=Module.finrank ℚ K * A) joint_zero
      (Eventually.of_forall fun n => (hv n).1 d' (hd' n))
  · intro s hs hg
    exact decay hx (C:=Module.finrank ℚ K * B) (fixed_zero hη)
      (Eventually.of_forall fun n => (hv n).2 s hs (hg n))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms bounds_pairs
