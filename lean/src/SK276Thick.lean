import SK184Rows
import SK267Sharp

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


/-- Arbitrarily long blocks with bounded gaps give arbitrarily long real
intervals covered by the same finite set of shifts. The two offsets in
each grid cell place the selected half-band entirely inside a good cell. -/
theorem thick276 {δ : ℝ} (hd : 0 < δ) {good : ℕ → Prop} {gap : ℕ}
    (hg : ∀ B T : ℕ, ∃ t ≥ B, ∀ j ∈ Set.Icc t (t+T), ∃ k ∈ Set.Icc j (j+gap), good k) :
    ∃ (N : ℕ) (f : Fin N → ℝ), ∀ B T : ℝ, ∃ t ≥ B, ∀ x ∈ Set.Icc 0 T,
      ∃ i : Fin N, ∃ k : ℕ, good k ∧
        δ * k ≤ t+x+f i ∧ t+x+f i + δ/2 ≤ δ*(k+1 : ℝ) := by
  let Z := Fin (gap+1) × Bool
  let e := Fintype.equivFin Z
  let shift : Z → ℝ := fun z => δ * z.1.val - if z.2 then δ/2 else 0
  refine ⟨_,shift ∘ e.symm,?_⟩
  intro B T
  obtain ⟨t,ht,h₀⟩ := hg ⌈B / δ⌉₊ ⌈T / δ⌉₊
  have hb : B ≤ δ * t :=
    (div_le_iff₀' hd).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
  refine ⟨δ * t,hb,?_⟩
  rintro x ⟨hx,hxT⟩
  let y := δ * t + x
  let j := ⌊y / δ⌋₊
  have hy : 0 ≤ y / δ := div_nonneg (add_nonneg (by positivity) hx) hd.le
  have hj : t ≤ j := Nat.le_floor ((le_div_iff₀' hd).mpr (le_add_of_nonneg_right hx))
  have hj' : j ≤ t + ⌈T / δ⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine (Nat.floor_le hy).trans ((div_le_iff₀' hd).mpr ?_)
    rw [Nat.cast_add,mul_add]
    exact add_le_add le_rfl (hxT.trans ((div_le_iff₀' hd).mp (Nat.le_ceil _)))
  obtain ⟨k,⟨hl,hr⟩,hk⟩ := h₀ j ⟨hj,hj'⟩
  let m : Fin (gap+1) := ⟨k-j,by omega⟩
  have hm : (m.val : ℝ) = k - (j : ℝ) := Nat.cast_sub hl
  have h1 : δ * j ≤ y := (le_div_iff₀' hd).mp (Nat.floor_le hy)
  have h2 : y < δ * (j + 1 : ℝ) := (div_lt_iff₀' hd).mp (Nat.lt_floor_add_one _)
  by_cases hh : y ≤ δ * j + δ/2
  · refine ⟨e (m,false),k,hk,?_⟩
    simp only [Function.comp_apply,Equiv.symm_apply_apply,shift, Bool.false_eq_true,
      ite_false,hm]
    constructor <;> linarith only [h1,hh]
  · refine ⟨e (m,true),k,hk,?_⟩
    simp only [Function.comp_apply,Equiv.symm_apply_apply,shift, ite_true,hm]
    constructor <;> linarith only [h2,hh]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.thick276
