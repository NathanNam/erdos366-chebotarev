import BandArchSamples
import BandArchTail

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace BandArch
variable {D E : Mesh} {i j M : ℕ}

def LimitAt (d : Pulse M) (a : ℕ) (φ : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop →
    (∀ n, 192 ≤ X n) → (∀ n, (D n).z 0 = 1) → (∀ n, (D n).z (D n).N = X n) →
    (∀ n, TableStep M (D n) (pulseTable d (X n))) →
    Tendsto (fun n => total (D n) (tableGrid (D n) (pulseTable d (X n)) a) φ) atTop (𝓝 L)

theorem edge_limit (hM : 2 < M) (d : Pulse M) {a : ℕ} (ha : a ∈ Ico 1 M)
    {φ : ℝ → ℝ} (hp : AntitoneOn φ (Set.Ici 192)) {B : ℝ} (hb : ∀ u, 192 ≤ u → B ≤ φ u) :
    ∃ L : ℝ, LimitAt d a φ L := by
  let Z := fun X : ℝ => max 192 X
  have exists_mesh (X : ℝ) : ∃ D : Mesh,
      D.z 0 = 1 ∧ D.z D.N = Z X ∧ TableStep M D (pulseTable d (Z X)) := by
    obtain ⟨D,h₀,he,ht,_⟩ := two_pulse_mesh hM d d (le_max_left 192 X)
    exact ⟨D,h₀,he,ht⟩
  choose P h0 h1 ht using exists_mesh
  let G₀ (X : ℝ) := total (P X) (tableGrid (P X) (pulseTable d (Z X)) a) φ
  have hZ (X : ℝ) : 192 ≤ Z X := le_max_left _ _
  have hA (X Y : ℝ) (h : Z X ≤ Z Y) :
      φ (Z Y) - φ (Z X) ≤ G₀ Y - G₀ X ∧ G₀ Y ≤ G₀ X := by
    have hv := total_tail hp (h0 X) (h0 Y) ((hZ X).trans (h1 X).ge)
      ((h1 X).le.trans (h.trans (h1 Y).ge))
      (pulse_samples ha (h1 X) (ht X)) (pulse_samples ha (h1 Y) (ht Y))
      (pulse_range (P Y) d (Z Y) a)
    rwa [h1 Y,h1 X] at hv
  have hmono : Antitone G₀ := fun x y h => (hA x y (max_le_max_left 192 h)).2
  have hl : BddBelow (Set.range G₀) := by
    refine ⟨G₀ 192 + (B - φ (Z 192)),?_⟩
    rintro _ ⟨x,rfl⟩
    have hh := hA 192 x (by simp [Z])
    linarith only [hh.1,hb _ (hZ x)]
  refine ⟨⨅ x, G₀ x,?_⟩
  intro X D hx hX hz he hh
  have hj := (tendsto_atTop_ciInf hmono hl).comp hx
  apply hj.congr'
  filter_upwards with n
  have hn : Z (X n) = X n := max_eq_right (hX n)
  have hw := total_tail hp (h0 (X n)) (hz n) ((hZ (X n)).trans (h1 (X n)).ge)
    ((h1 (X n)).le.trans (hn.le.trans (he n).ge)) (pulse_samples ha (h1 (X n)) (ht (X n)))
    (pulse_samples ha (he n) (hh n)) (pulse_range (D n) d (X n) a)
  rw [he n,h1 (X n),hn,sub_self] at hw
  change total (P (X n)) (tableGrid (P (X n)) (pulseTable d (Z (X n))) a) φ = _
  rw [hn]
  exact le_antisymm (sub_nonneg.mp hw.1) hw.2

end BandArch
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.BandArch
#print axioms edge_limit
