import PulseSpectrum

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open DirichletCharacter Filter
open scoped Topology

/-- Left and right transforms on the native positive real axis.
The coefficient at the exceptional prime has already been allocated. -/
def ArchTransfer {M : ℕ} (D : ℕ → Mesh) (x y : ℕ → Profile ℕ) (f g : Profile ℕ) : Prop :=
  Tendsto (fun n => archPart M (D n) (x n) (y n)) atTop
    (𝓝 (∑ χ : DirichletCharacter ℂ M, archValue χ f g))

def ContactTransfer {M : ℕ} [NeZero M] (D : ℕ → Mesh) (x y : ℕ → Profile ℕ)
    (f g : Profile ℕ) : Prop :=
  Tendsto (fun n => primePart M (D n) (x n) (y n)) atTop
    (𝓝 (∑ χ : DirichletCharacter ℂ M, primeValue χ f g))

theorem pair_of_transforms [NeZero M] {D : ℕ → Mesh} {x y : ℕ → Profile ℕ}
    {f g : Profile ℕ}
    (ha : ArchTransfer (M:=M) D x y f g)
    (hp : ContactTransfer (M:=M) D x y f g) :
    Tendsto (fun n => tablePair M (D n) (x n) (y n)) atTop (𝓝 0) := by
  unfold ArchTransfer at ha
  unfold ContactTransfer at hp
  have h := ha.add hp
  rw [on_components] at h
  exact h.congr' (Eventually.of_forall fun n => (pieces M (D n) (x n) (y n)).symm)

def pulseSeq (d : Pulse M) (X : ℕ → ℝ) (n : ℕ) := pulseTable d (X n)

abbrev TestLaw := (ℕ → Mesh) → (ℕ → Profile ℕ) → (ℕ → Profile ℕ) →
    Profile ℕ → Profile ℕ → Prop

def OnTwo (M : ℕ) (H : TestLaw) : Prop :=
  ∀ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop →
    (∀ n, 192 ≤ X n) → (∀ n, (D n).z 0 = 1) → (∀ n, (D n).z (D n).N = X n) →
    ∀ d : Pulse M, (∀ n, TableStep M (D n) (pulseTable d (X n))) →
      ∀ e : Pulse M, (∀ n, TableStep M (D n) (pulseTable e (X n))) →
        H D (pulseSeq d X) (pulseSeq e X) (fullPulse d) (fullPulse e)

def OnTest (M : ℕ) (H : TestLaw) : Prop :=
  ∀ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop →
    (∀ n, 192 ≤ X n) → (∀ n, (D n).z 0 = 1) → (∀ n, (D n).z (D n).N = X n) →
    ∀ d : Pulse M, (∀ n, TableStep M (D n) (pulseTable d (X n))) →
      ∀ s : ℕ → ℝ → Prop, TableStep M grid (tableBit s) →
        (∀ n, TableStep M (D n) (tableBit s)) →
        H D (pulseSeq d X) (fun _ => tableBit s) (fullPulse d) (tableBit s)

theorem two_of_transforms [NeZero M] (ha : OnTwo M (ArchTransfer (M:=M)))
    (hp : OnTwo M (ContactTransfer (M:=M))) : TwoPulseAt M := by
  intro X D ht hL h0 h1 d hd e he
  exact pair_of_transforms (ha X D ht hL h0 h1 d hd e he) (hp X D ht hL h0 h1 d hd e he)

theorem test_of_transforms [NeZero M] (ha : OnTest M (ArchTransfer (M:=M)))
    (hp : OnTest M (ContactTransfer (M:=M))) : FixedTestAt M := by
  intro X D ht hL h0 h1 d hd s hg hs
  exact pair_of_transforms (ha X D ht hL h0 h1 d hd s hg hs) (hp X D ht hL h0 h1 d hd s hg hs)

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.pair_of_transforms
#print axioms Reflection.two_of_transforms
#print axioms Reflection.test_of_transforms
