import SK249Port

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
/-- Scalar elements with the correct table give literal one-dimensional
bases. There is no loss of tolerance in either direction. -/
theorem direct249 (hD : partition d D) {η ρ : ℝ} (hr : 1 < ρ) (j : ℕ) :
    element249 D (port249 d D i σ) η ρ j ↔ atBand d T D (some i) σ η ρ j := by
  unfold element249
  rw [portTarget249 d D i σ hD]
  simp only [portQuota249]
  constructor
  · rintro ⟨a,ha,hf,harch⟩
    obtain ⟨b,hb⟩ : ∃ b : Module.Basis (Idx n (some i)) E (Idx n (some i) → E),
        ∀ l, b l = fun _ => a :=
      startBasis179 (fun (_ _ : Fin 1) => a) (fun r =>
        ⟨ha, fun l hl => (hl.ne (Subsingleton.elim l r)).elim⟩)
    refine ⟨b,fun l => ?_⟩
    rw [hb l]
    refine ⟨fun p v => ?_,fun τ _ => harch τ⟩
    have hp : v.val.resPrime = p := Subtype.ext v.property
    apply scalarLocal183 d T D i σ (ρ^j) ρ p v a (scalarQ183 d D i σ (ρ^j) ρ v.val)
    · simpa only [hp] using hf v.val
    · simpa only [hp] using scalarOn183 d D i σ (pow_pos (zero_lt_one.trans hr) j) hr v.val
    · simpa only [hp] using scalarOff183 d D i σ (ρ^j) ρ v.val
  · rintro ⟨b,hb⟩
    let l : Idx n (some i) := (0 : Fin 1)
    refine ⟨b l l,?_,fun v => inverse248 d T D i σ (pow_pos (zero_lt_one.trans hr) j)
      hr v (b l) ((hb l).1 _ ⟨v,rfl⟩),fun τ => (hb l).2 τ l⟩
    intro hz
    apply b.ne_zero l
    funext a
    rw [show a = l from Subsingleton.elim (α := Fin 1) a l]
    exact hz


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.direct249
