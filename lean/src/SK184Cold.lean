import SK184Prime
import SK184CoordWin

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

/-- A concrete test with every mixed coordinate and all its conjugates.
This settles the cold deficit alone. These undivided coordinates do
not assert the price savings required of shifted short-basis windows. -/
theorem cold184 (hr : shortRows86) (hi : Imaginary E) (hx : Nonrational x y)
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

        let T := plain184 d b U a l + coordWins184 d t a (carrier184 d a hδ k)
        let deficit := sys.C.cost (plain d b t U a l) - sys.C.cost T
        deficit ≤ ε / Real.log p.val ∧ deficit ≤ ε ∧ (m:ℝ) * deficit ≤ C * ε := by
  obtain ⟨r,hp,hb⟩ := prime184 d b t U a l sys hr hi hx hn he hd h hη hg hf
  refine ⟨r,hp,fun δ hδ hlt => ?_⟩
  obtain ⟨C,hC,hs⟩ := hb δ hδ hlt
  refine ⟨C,hC,fun ε hε R => ?_⟩
  obtain ⟨p,hu,m,hm,hp⟩ := hs ε hε R
  refine ⟨p,hu,m,hm,fun B => ?_⟩
  obtain ⟨k,hk,hcov,hw⟩ := hp B
  let D := carrier184 d a hδ k
  have hn := hw _ (coordBase184 d b t U a l D) (fun j Z => coordHas184 d b t U a l D j Z)
  have hl : 1 ≤ Real.log p.val := (max_le_iff.mp hu).1
  have hx : 0 < Real.log p.val := zero_lt_one.trans_le hl
  refine ⟨k,hk,hcov,hn,hn.trans (div_le_self hε.le hl),?_⟩
  apply (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg m)).trans
  apply (mul_le_mul_of_nonneg_right hm (div_nonneg hε.le hx.le)).trans
  rw [mul_assoc,mul_div_cancel₀ _ hx.ne']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cold184
