import Z19Flag

namespace Erdos366.Aligned
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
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
open Erdos366.Diagonal Erdos366.Sep
open Erdos366.Rho Erdos366.Bands MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s : Set ℝ} {l d m k n J : ℕ}
    {E : Type} [Field E] [NumberField E] {α : Type}

/-- The fitted tensor master preserves a binary maximum. -/
theorem raw_join (I : Sector) (E : Type) [Field E] [NumberField E] (f g : ℝ → ℝ)
    (hf : Fits Z n (zoomed v.resPrime κ d f)) (hg : Fits Z n (zoomed v.resPrime κ d g)) :
    unshifted Z E n d I (f ⊔ g) = unshifted Z E n d I f ⊔ unshifted Z E n d I g := by
  change (multi Z E (master Z I (Cyclic.join_fit hf hg))).raw =
    (multi Z E (master Z I hf)).raw ⊔ (multi Z E (master Z I hg)).raw
  rw [Cyclic.join_master I hf hg, Bands.multi_join, BProbe.raw_sup]

theorem flag_pair (I : Sector) (M : Matrix (Fin m) (Fin m) (𝓞 E)) (b : Plane)
    (f g : Fin m → ℝ → ℝ)
    (hf : ∀ j, Fits Z n (zoomed v.resPrime κ d (f j)))
    (hg : ∀ j, Fits Z n (zoomed v.resPrime κ d (g j))) :
    flagRead Z I n d M b (fun j => f j ⊔ g j) =
      flagRead Z I n d M b f ⊔ flagRead Z I n d M b g := by
  unfold flagRead
  rw [← Probe.pull_sup]
  congr 1
  apply le_antisymm
  · refine Probe.le_iff.mpr fun W y h => ?_
    rw [World.has_sup, World.has_pi, World.has_pi] at h
    rw [World.has_pi]
    intro j
    rw [raw_join I E _ _ (hf j) (hg j), Probe.shift_sup, Probe.pull_sup, World.has_sup]
    exact ⟨h.1 j,h.2 j⟩
  · refine Probe.le_iff.mpr fun W y h => ?_
    rw [World.has_pi] at h
    rw [World.has_sup,World.has_pi,World.has_pi,← forall_and]
    intro j
    specialize h j
    rw [raw_join I E _ _ (hf j) (hg j), Probe.shift_sup, Probe.pull_sup, World.has_sup] at h
    exact h

end
end Erdos366.Aligned
