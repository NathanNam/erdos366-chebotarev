import SK278End
import SK243End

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
open scoped BigOperators
variable (T : Family E) (D : Mesh) (i : S) (σ τ : Gal(E/ℚ))

/-- The lower endpoint of every resonant cell tends beyond every
exceptional finite place, simultaneously in the cell and automorphism. -/
theorem resonant303 {ρ : ℝ} (hr : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ v : FinPlace E, (∃ m, resonant D (ρ^j) ρ v.resPrime m) →
      ∀ r : Gal(E/ℚ), frob (r • v) = r * frob v * r⁻¹ := by
  let bad := {v : FinPlace E | ¬ ∀ r : Gal(E/ℚ), frob (r • v) = r * frob v * r⁻¹}
  have hb : bad.Finite := eventually_all.mpr (fun r => conjugate240 r)
  let K := hb.toFinset.sup (fun v => v.resPrime.val)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_gt_atTop ((K:ℝ)*D.z D.N))] with j hj
  rintro v ⟨m,hm⟩
  by_contra h
  have hk : v.resPrime.val ≤ K := Finset.le_sup (f := fun v : FinPlace E => v.resPrime.val)
    (hb.mem_toFinset.mpr h)
  have hle : (v.resPrime.val:ℝ) ≤ K := by exact_mod_cast hk
  have ht := (div_le_iff₀ (bandPos183 D le_rfl)).mp (resonantOuter183 D hm).1
  exact hj.not_ge ((le_mul_of_one_le_left (pow_pos (zero_lt_one.trans hr) j).le hr.le).trans
    (ht.trans (mul_le_mul_of_nonneg_right hle (bandPos183 D le_rfl).le)))

/-- Equal tables after rotating the arithmetic label. -/
def moved303 (r : Gal(E/ℚ)) : Prop :=
  ∀ φ : Gal(E/ℚ), ∀ m < D.N,
    port249 d D i σ (r*φ*r⁻¹) m = port249 d D i τ φ m

omit [IsGalois ℚ E] in
theorem quota303 {ρ : ℝ} (hr : 1 < ρ) (j : ℕ) (v : FinPlace E)
    {r : Gal(E/ℚ)} (h : moved303 d D i σ τ r)
    (hc : (∃ m, resonant D (ρ^j) ρ v.resPrime m) → frob (r • v) = r * frob v * r⁻¹) :
    quota249 D (port249 d D i σ) (ρ^j) ρ (r • v) =
      quota249 D (port249 d D i τ) (ρ^j) ρ v := by
  simp only [quota249,FinPlace.resPrime_smul]
  by_cases hx : ∃ m, resonant D (ρ^j) ρ v.resPrime m
  · obtain ⟨m,hm⟩ := hx
    have hs := pow_pos (zero_lt_one.trans hr) j
    rw [constOn200 D _ hs hr hm,constOn200 D _ hs hr hm,hc ⟨m,hm⟩]
    exact h _ m hm.1
  simp only [constQ200,dite_eq_right hx]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.resonant303
#print axioms Erdos366.Skeleton.Neutral.moved303
#print axioms Erdos366.Skeleton.Neutral.quota303
