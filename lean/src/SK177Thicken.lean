import SK175Selected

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

/-- Bridge a bounded-gap set of indices to the real-translate premise
of Periods.covering. Each selected half-width band is inside a good
full-width band. Only two offsets per gap are used. -/
theorem thick177 {δ : ℝ} (hd : 0 < δ) {good : ℕ → Prop} {gap : ℕ}
    (hg : ∀ᶠ j : ℕ in atTop, ∃ k ∈ Set.Icc j (j+gap), good k) :
    ∃ (N : ℕ) (f : Fin N → ℝ),
      ∀ᶠ x : ℝ in atTop, ∃ i : Fin N, ∃ k : ℕ, good k ∧
        δ * k ≤ x + f i ∧ x + f i + δ/2 ≤ δ * (k+1 : ℝ) := by
  let Z := Fin (gap+1) × Bool
  let e := Fintype.equivFin Z
  let shift : Z → ℝ := fun z => δ * z.1.val - if z.2 then δ/2 else 0
  refine ⟨_,shift ∘ e.symm,?_⟩
  obtain ⟨j₀,h₀⟩ := eventually_atTop.1 hg
  filter_upwards [eventually_ge_atTop (δ * j₀)] with x hx
  let j := ⌊x / δ⌋₊
  have hx0 : 0 ≤ x / δ := div_nonneg (le_trans (by positivity) hx) hd.le
  have hj : j₀ ≤ j := (Nat.le_floor ((le_div_iff₀' hd).mpr hx))
  obtain ⟨k,⟨hl,hr⟩,hk⟩ := h₀ j hj
  let m : Fin (gap+1) := ⟨k-j,by omega⟩
  have hm : (m.val : ℝ) = k - (j : ℝ) := Nat.cast_sub hl
  have h1 : δ * j ≤ x := (le_div_iff₀' hd).mp (Nat.floor_le hx0)
  have h2 : x < δ * (j + 1 : ℝ) := (div_lt_iff₀' hd).mp (Nat.lt_floor_add_one _)
  by_cases hh : x ≤ δ * j + δ/2
  · refine ⟨e (m,false),k,hk,?_⟩
    simp only [Function.comp_apply,Equiv.symm_apply_apply,shift, Bool.false_eq_true,
      ite_false,hm]
    constructor <;> linarith
  · refine ⟨e (m,true),k,hk,?_⟩
    simp only [Function.comp_apply,Equiv.symm_apply_apply,shift, ite_true,hm]
    constructor <;> linarith

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.thick177
