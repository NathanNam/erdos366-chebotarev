import AA19Dominate
import Y19Source

namespace Erdos366.Cells
noncomputable section
open Erdos366.Bands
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
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {l d m : ℕ}
    (I : Sector) {E : Type} [Field E] [NumberField E]
    {α : Type} {s : α → Set ℝ} (B : ∀ i, Frame Z (l+1) d (s i))
local notation "Y" => (fun _ => Fin m → ModO E (v.resPrime.val ^ (l+1)))

variable [IsGalois ℚ E]
    {ι : α → Type} [∀ i, Fintype (ι i)]
    (τ : ∀ i, ι i → Layer.Slot v.resPrime E) (q : ∀ i, ι i → ℕ)
    (P : ℕ) (a : ∀ i, ι i → Fin m → 𝓞 E) (M : Matrix (Fin m) (Fin m) (𝓞 E))
    (F : Coordinates v.resPrime E m) (t : α → Fin m → Tilt v.resPrime) (x : α → Tilt v.resPrime)
    (he : ∀ i, nu v.resPrime (x i) ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (hle : ∀ i j, nu v.resPrime (t i j) ≤ nu v.resPrime (x i))

/-- Spectral 8027–8069 for a finite disjoint partition with constant
energies on each piece. The multiplier acts once on the joined readings.
The occurrence type may vary across the pieces. -/
theorem partition_increment_mod (S : Finset α)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (s i) (s j))
    (hi : Inside v.resPrime.val (⋃ i ∈ S, s i))
    (hM : ∀ i j, (v.resPrime.val : (prism v.resPrime).R E)^(l+1) ∣
      (LinearMap.toMatrix' F.symm.toLinearMap) i j - (prism v.resPrime).const E (M i j))
    (hx : ∀ i, x i ≠ 0) (ht : ∀ i j, t i j ≠ 0)
    (hL : ∀ i, enough (τ i) (q i) (x i) (l+1))
    (b : Plane) (rows : ∀ i, List (ι i)) (hr : ∀ i k, k ∈ rows i) :
    let G := fun i => modFlag (B i) I M (t i) (he i) (hle i) b
    let J := fun i => modList (B i) I (τ i) (q i) (a i) (he i) b (rows i)
    (stack b S G ⊔ (stack b S J).pull b (times Y P)).cap b - (stack b S G).cap b =
      BProbe.scale Z.U I (∑ i ∈ S,
        (nu v.resPrime (x i) * ∑ k, (q i k : ℝ) -
          finiteCost (τ i) (q i) P (rowsOver v.resPrime (a i)) F (t i) (x i)) * width (s i)) := by
  intro G J
  have hl : ∀ i, Probe.tap b ≤ G i := fun _ => Probe.tap_le_pull _ _ _
  have hu : ∀ i, G i ⊔ (J i).pull b (times Y P) ≤ (roof (B i) I E m).raw.shift b :=
    fun i => mod_below_mod (B i) I E m (τ i) (q i) P (a i) M F (t i) (he i) (hle i)
      hM (hx i) (ht i) b (rows i)
  rw [merge I B S b G J (times Y P) hl hu hd hi,map_sum]
  refine Finset.sum_congr rfl fun i h => ?_
  have his : Inside v.resPrime.val (s i) := by
    obtain ⟨D,hD,h'⟩ := hi
    exact ⟨D,(Set.subset_iUnion_of_subset i (Set.subset_iUnion_of_subset h
      (Set.Subset.refl (s i)))).trans hD,h'⟩
  exact literal_increment_mod (B i) I (τ i) (q i) P (a i) M F (t i) (he i) (hle i) his
    hM (hx i) (ht i) (hL i) b (rows i) (hr i)

end
end Erdos366.Cells
