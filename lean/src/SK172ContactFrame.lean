import SK171Mean

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.RealLocal Global366.Jet.L63
open Erdos366.Layer Erdos366.Transport Erdos366.Cells MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 7200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

variable {x y : E} {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
    (d : Presentation x y P S L n) (i : ↥d.positiveMass) (l : L)
    (w : FinPlace E)
local notation "q" => (w.resPrime.val:ℝ)

omit [IsGalois ℚ E] in
/-- On the mesh contact band every active integer shift lies in the
finite forward range. The upper endpoint is excluded. -/
theorem leafShiftRange (u : ℝ) (hu : u ∈ Set.Ico (d.mesh.z 0) (q * d.mesh.z 0))
    (s : ℤ) (σ : Gal(E/ℚ)) (h : d.marked i.val l σ (q^s*u)) :
    0 ≤ s ∧ s < (d.mesh.M:ℤ) := by
  have hp : 1 < q := by exact_mod_cast w.resPrime.property.one_lt
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast w.resPrime.property.two_le
  have pos := d.mesh.positive
  have hu' := pos.trans_le hu.1
  have active : q^s*u ∈ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N) := by
    by_contra hf
    have eq := (d.leafStep i.val l).off_grid σ (q^s*u) (by positivity) hf
    simp [SlotEnergy.indicator,h] at eq
  constructor
  · by_contra! hn
    have aux : q^s ≤ q^(-1:ℤ) := (zpow_right_strictMono₀ hp).monotone (by omega)
    have hlt : q^s*u < d.mesh.z 0 := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right aux hu'.le)
      rw [zpow_neg_one,inv_mul_lt_iff₀ (zero_lt_one.trans hp)]
      exact hu.2
    exact hlt.not_ge active.1
  · by_contra! hn
    have aux : (2:ℝ)^d.mesh.M ≤ q^s := by
      refine (pow_le_pow_left₀ (by norm_num) h2 d.mesh.M).trans ?_
      rw [← zpow_natCast]
      exact (zpow_right_strictMono₀ hp).monotone hn
    apply active.2.not_ge
    refine d.mesh.covers.trans ?_
    rw [mul_comm]
    exact mul_le_mul aux hu.1 pos.le (by positivity)

variable {β : Type} [Fintype β] (A : Erdos366.Cells.Family w.resPrime β)
    (g : β → Gal(E/ℚ)) (h : Erdos366.Scalar.Pieces (v := w) A g)
    (hm : ∀ σ : Gal(E/ℚ), ∀ t : ℝ, 0 < t →
      (d.marked i.val l σ t ↔ ∃ j, g j = σ ∧ share d l * t ∈ A.active j))

omit [IsGalois ℚ E] in
include hm in
/-- Index the scalar alignment by precisely the marked forward slots. -/
theorem leafIndices (u : ℝ) (hu : u ∈ Set.Ico (d.mesh.z 0) (q * d.mesh.z 0)) :
    let D := Erdos366.Cells.data A (tag (v := w) (Erdos366.SplitDigits.incl w) g)
      (fun _ => 1) (Erdos366.Scalar.ones E β) (Erdos366.Scalar.free_ones A _ g h)
    ∃ e : aligned D (share d l * u) → Fin d.mesh.M × Gal(E/ℚ),
      Function.Injective e ∧ (∀ z, ((e z).1.val:ℤ) = z.val.1 ∧ (e z).2 = g z.val.2) ∧
      ∀ (k : Fin d.mesh.M) σ, d.marked i.val l σ (q^k.val*u) ↔ ∃ z, e z = (k,σ) := by
  intro D
  have hp : 0 < q := by exact_mod_cast w.resPrime.property.pos
  have hu' := d.mesh.positive.trans_le hu.1
  have act (z : aligned D (share d l * u)) : d.marked i.val l (g z.val.2) (q^z.val.1*u) := by
    apply (hm _ _ (by positivity)).mpr
    refine ⟨z.val.2,rfl,?_⟩
    rw [mul_left_comm]
    exact z.property
  have bnd (z : aligned D (share d l * u)) := leafShiftRange d i l w u hu _ _ (act z)
  let e (z : aligned D (share d l * u)) : Fin d.mesh.M × Gal(E/ℚ) :=
    (⟨z.val.1.toNat,by have := bnd z; omega⟩,g z.val.2)
  have ex (z : aligned D (share d l * u)) : ((e z).1.val:ℤ) = z.val.1 :=
    Int.toNat_of_nonneg (bnd z).1
  refine ⟨e,?_,fun z => ⟨ex z,rfl⟩,?_⟩
  · intro z t he
    have hh : z.val.1 = t.val.1 := by rw [← ex z,← ex t,he]
    refine Subtype.ext (Prod.ext hh (h _ _ (congrArg Prod.snd he) _ z.property ?_))
    rw [hh]
    exact t.property
  · intro k σ
    constructor
    · intro hh
      obtain ⟨j,hj,ht⟩ := (hm σ _ (by positivity)).mp hh
      have hz : ((k.val:ℤ),j) ∈ aligned D (share d l * u) := by
        change q^(k.val:ℤ) * (share d l * u) ∈ A.active j
        rw [zpow_natCast,mul_left_comm]; exact ht
      exact ⟨⟨_,hz⟩,Prod.ext (Fin.ext (Int.toNat_natCast k.val)) hj⟩
    · rintro ⟨z,hz⟩
      have hh := act z
      have he' : g z.val.2 = σ := congrArg Prod.snd hz
      rw [he',← ex z,hz,zpow_natCast] at hh
      exact hh

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.leafShiftRange
#print axioms Erdos366.Skeleton.Neutral.leafIndices
