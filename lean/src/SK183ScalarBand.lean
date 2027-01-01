import SK183ScalarLocal
import SK179Basis

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Global366 Global366.SlotEnergy Erdos366.Skeleton.ShortRows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))
  (η ρ : ℝ) (j : ℕ)

/-- A strict finite mean bound suffices for the preprint's scalar
basis, with no generic-place or asymptotic exceptions. -/
theorem scalarBand183 (q : FinPlace E → ℕ)
    (hq : ∀ v : FinPlace E, ∀ m, resonant D (ρ^j) ρ v.resPrime m →
      q v = d.scalar i ((frob v)⁻¹ * σ) ((D.z m + D.z (m+1))/2))
    (hoff : ∀ v : FinPlace E, (¬∃ m, resonant D (ρ^j) ρ v.resPrime m) → q v = 0)
    {M : ℝ} (hm : HasMean (scalarCost183 q) M)
    (hbig : |Real.log (discr E)| / Module.finrank ℚ E + 1 <
      ρ^j * (-ShortRows.delta d (some i) + η) + M) :
    atBand d T D (some i) σ η ρ j := by
  obtain ⟨a,ha,hf,harch⟩ := scalarMean183 q _ hm hbig
  obtain ⟨b,hb⟩ : ∃ b : Module.Basis (Idx n (some i)) E (Idx n (some i) → E),
      ∀ l, b l = fun _ => a :=
    startBasis179 (fun (_ _ : Fin 1) => a) (fun r =>
      ⟨ha, fun l hl => (hl.ne (Subsingleton.elim l r)).elim⟩)
  refine ⟨b,fun l => ?_⟩
  rw [hb l]
  refine ⟨fun p v => ?_,fun τ _ => harch τ⟩
  have hp : v.val.resPrime = p := Subtype.ext v.property
  apply scalarLocal183 d T D i σ (ρ^j) ρ p v a (q v.val)
  · simpa only [hp] using hf v.val
  · simpa only [hp] using hq v.val
  · simpa only [hp] using hoff v.val

/-- Actual arithmetic pole orders, including empty bands and zero-order cells. -/
theorem scalarAt183 (hρ : 1 < ρ) {M : ℝ}
    (hm : HasMean (scalarCost183 (scalarQ183 d D i σ (ρ^j) ρ)) M)
    (hbig : |Real.log (discr E)| / Module.finrank ℚ E + 1 <
      ρ^j * (-ShortRows.delta d (some i) + η) + M) :
    atBand d T D (some i) σ η ρ j :=
  scalarBand183 d T D i σ η ρ j _
    (scalarOn183 d D i σ (pow_pos (zero_lt_one.trans hρ) j) hρ)
    (scalarOff183 d D i σ (ρ^j) ρ) hm hbig

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalarBand183
#print axioms Erdos366.Skeleton.Neutral.scalarAt183
