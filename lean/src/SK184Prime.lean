import SK184Rows
import SK184PlainCost
import SK184OrbitPlace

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
open WindowPrice

variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
    (sys : WindowPrice.System E)

def carrier184 {δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (k : Option S × Gal(E/ℚ) → Fin m → ℕ) (j : tapIndex184 d a)
    (σ : Gal(E/ℚ)) (i : Fin m) : Band :=
  (logBand hδ (δ * k (SlotEnergy.block j.2.2,σ) i)).scale a.κ₀ a.pos

/-- A common ordinary prime supplies the scaled orbital covers for all
actual taps. Only the windows need verification for a trial T. -/
theorem prime184 (hr : shortRows86) (hi : Imaginary E) (hx : Nonrational x y)
    (hn : 0 < n) (he : Even n) (hd : d.Regular) (h : inputs d b)
    {η : ℝ} (hη : 0 < η) {M : ℝ} (hg : gaps d b M t) (hf : ∀ i, 0 ≤ a.floor i) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < r →
    ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ R : ℝ,
      ∃ p : Nat.Primes, max 1 R ≤ Real.log p.val ∧
      ∃ m : ℕ, (m:ℝ) ≤ C * Real.log p.val ∧
        ∀ B : ℝ, ∃ k : Option S × Gal(E/ℚ) → Fin m → ℕ,
        (∀ z j, (0 < k z j ∧ atBand d b.family d.mesh z.1 z.2 η (Real.exp δ) (k z j)) ∧
          B ≤ δ*k z j) ∧
        (∀ z, CoversOrbit184 p (Nat.card (Gal(E/ℚ))) (fun j => logBand hδ (δ*k z j))) ∧
        ∀ T : Test E (first d a).env, plain184 d b U a l ≤ T →
        (∀ j : tapIndex184 d a, ∀ Z : ScaledModel sys.v₀ 0,
          HasWindows184 (ι := fun _ => Fin m) (cut184 d a j) Z (carrier184 d a hδ k j)
            (topY184 d t a j) (signalY184 d a j) T) →
        sys.C.cost (plain d b t U a l) - sys.C.cost T ≤ ε / Real.log p.val := by
  obtain ⟨r,hp,hb⟩ := bands184 d b hr hi hx hn he hd h hη
  refine ⟨r,hp,fun δ hδ hlt => ?_⟩
  obtain ⟨C,hC,hs⟩ := hb δ hδ hlt
  refine ⟨C,hC,fun ε hε R => ?_⟩
  obtain ⟨R₁,h₁⟩ := restore184 d b t U a l sys hg hf hε
  obtain ⟨R₂,h₂⟩ := good184 E
  obtain ⟨p,hu,m,hm,hp⟩ := hs (max (max 1 R) (max R₁ R₂))
  rcases max_le_iff.mp hu with ⟨hrp,ht⟩
  obtain ⟨h₁p,h₂p⟩ := max_le_iff.mp ht
  obtain ⟨v,rfl,hv⟩ := h₂ p h₂p
  refine ⟨_,hrp,m,hm,fun B => ?_⟩
  obtain ⟨k,hk,hcov⟩ := hp B
  refine ⟨k,hk,hcov,fun T hT hw => h₁ hv h₁p T hT fun j =>
    ⟨m,carrier184 d a hδ k j,fun σ => ?_,hw j⟩⟩
  exact (hcov (SlotEnergy.block j.2.2,σ)).scale a.pos

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.carrier184
#print axioms Erdos366.Skeleton.Neutral.prime184
