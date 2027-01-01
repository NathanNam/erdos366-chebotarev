import SK276Runs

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


/-- A sufficiently fine grid has whole cells inside every selected coarse
cell. On each block the gap grows by at most one coarse cell before scaling. -/
theorem rescale277 {f g : ℕ → Prop} {δ ε : ℝ} (he : 0 < ε) (hsmall : 2*ε ≤ δ)
    (h : runs276 f)
    (ht : ∀ j k : ℕ, f j → δ*j ≤ ε*k → ε*((k:ℝ)+1) ≤ δ*((j:ℝ)+1) → g k) :
    runs276 g := by
  have hle : ε ≤ δ := by linarith
  have hd := he.trans_le hle
  have rounding (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
      a ≤ b * ⌈a/b⌉₊ ∧ b * ⌈a/b⌉₊ ≤ a+b := by
    refine ⟨(div_le_iff₀' hb).mp (Nat.le_ceil _),?_⟩
    have hu := mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (div_nonneg ha hb.le)).le hb.le
    rwa [mul_add,mul_div_cancel₀ _ hb.ne',mul_one] at hu
  obtain ⟨gap,hg⟩ := h
  let D := ⌈δ * ((gap:ℝ)+1) / ε⌉₊
  have hD : δ * ((gap:ℝ)+1) ≤ ε * D := (div_le_iff₀' he).mp (Nat.le_ceil _)
  refine ⟨D,?_⟩
  intro B T
  obtain ⟨t,htB,hf⟩ := hg B (T+1)
  let s := ⌈δ * t / ε⌉₊
  obtain ⟨hs,hs'⟩ : δ * t ≤ ε * s ∧ ε * s ≤ δ * t + ε :=
    rounding _ _ (by positivity) he
  have hts : t ≤ s := (Nat.cast_le (α := ℝ)).mp ((mul_le_mul_iff_right₀ he).mp
    ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg t)).trans hs))
  refine ⟨s,htB.trans hts,?_⟩
  rintro n ⟨hn,hn'⟩
  let j := ⌈ε * n / δ⌉₊
  obtain ⟨hj,hj'⟩ : ε * n ≤ δ * j ∧ δ * j ≤ ε * n + δ :=
    rounding _ _ (by positivity) hd
  have htj : t ≤ j := (Nat.cast_le (α := ℝ)).mp ((mul_le_mul_iff_right₀ hd).mp
    (hs.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) he.le).trans hj)))
  have hjT : j ≤ t + (T+1) := by
    change ⌈ε * n / δ⌉₊ ≤ _
    rw [Nat.ceil_le,div_le_iff₀' hd]
    have hnT := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hn') he.le
    push_cast at hnT ⊢
    linarith only [hnT,hs',hle,mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg T)]
  obtain ⟨i,⟨hi,hi'⟩,hfi⟩ := hf j ⟨htj,hjT⟩
  let k := ⌈δ * i / ε⌉₊
  obtain ⟨hk,hk'⟩ : δ * i ≤ ε * k ∧ ε * k ≤ δ * i + ε :=
    rounding _ _ (by positivity) he
  refine ⟨k,⟨?_,?_⟩,ht i k hfi hk ?_⟩
  · exact (Nat.cast_le (α := ℝ)).mp ((mul_le_mul_iff_right₀ he).mp
      (hj.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hd.le).trans hk)))
  · change ⌈δ * i / ε⌉₊ ≤ _
    rw [Nat.ceil_le,div_le_iff₀' he]
    have hgap := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi') hd.le
    push_cast at hgap ⊢
    linarith only [hgap,hj',hD]
  · linarith only [hk',hsmall]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rescale277
