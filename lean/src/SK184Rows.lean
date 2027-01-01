import SK184Mesh
import SK184Common
import SK177Apply

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Beal.NeutralSubstitution

variable (b : Stage d)

/-- Apply the original short-bases premise with the actual presentation
mesh. The width is common even if the bounded-gap parameters are not. -/
theorem width184 (hr : shortRows86) (hi : Imaginary E) (hx : Nonrational x y)
    (hn : 0 < n) (he : Even n) (hd : d.Regular) (h : inputs d b)
    {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ ∈ Set.Ioo 0 r, ∀ z : Option S × Gal(E/ℚ), ∃ gap : ℕ,
    ∀ᶠ j : ℕ in atTop, ∃ k ∈ Set.Icc j (j+gap), 0 < k ∧
      atBand d b.family d.mesh z.1 z.2 η (Real.exp δ) k := by
  choose r hp hgood using fun z : Option S × Gal(E/ℚ) =>
    hr E hi x y hx b.family h.1 h.2.1 n hn he P S L d hd d.mesh
      (partition184 d hd) z.1 z.2 η hη
  obtain ⟨z,_,hle⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
  exact ⟨r z,hp z,fun δ hδ i => hgood i δ ⟨hδ.1,hδ.2.trans_le (hle i (Finset.mem_univ i))⟩⟩

/-- A period can be chosen before the lower cutoff B. The index sets
are genuine short-row bands for every block and every conjugate. -/
theorem bands184 (hr : shortRows86) (hi : Imaginary E) (hx : Nonrational x y)
    (hn : 0 < n) (he : Even n) (hd : d.Regular) (h : inputs d b)
    {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < r →
    ∃ C > (0 : ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ Real.log p.val ∧
      ∃ m : ℕ, (m:ℝ) ≤ C * Real.log p.val ∧
        ∀ B : ℝ, ∃ k : Option S × Gal(E/ℚ) → Fin m → ℕ,
        (∀ z j, (0 < k z j ∧ atBand d b.family d.mesh z.1 z.2 η (Real.exp δ) (k z j)) ∧
          B ≤ δ*k z j) ∧
        ∀ z, CoversOrbit184 p (Nat.card (Gal(E/ℚ))) (fun j => logBand hδ (δ*k z j)) := by
  obtain ⟨r,hp,hg⟩ := width184 d b hr hi hx hn he hd h hη
  exact ⟨r,hp,fun δ hδ hlt => common184 _ Nat.card_pos hδ
    (fun (z : Option S × Gal(E/ℚ)) k => 0 < k ∧
      atBand d b.family d.mesh z.1 z.2 η (Real.exp δ) k) (hg δ ⟨hδ,hlt⟩)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.width184
#print axioms Erdos366.Skeleton.Neutral.bands184
