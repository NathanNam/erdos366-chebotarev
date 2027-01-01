import SK183Gap
import SK183MinRank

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


open OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (Basis)

omit [IsGalois ℚ E] in
/-- Two-row core of Spectral 8.6. The volume condition is imposed only
at large scales, and the line bounds are required only on deficient bands.
H can be a constant times one plus the height of a line. -/

theorem boxRun183 (A : Set (FinPlace E)) (hA : A.Finite) :
    ∃ C : ℝ, ∀ (ρ Δ ε : ℝ), 1 < ρ → 0 < ε →
    ∀ (F : ℕ → FinPlace E → Box E)
      (H : Submodule E (Row E) → ℝ) (L : ℝ),
    let R := fun j : ℕ => ρ^j * (-Δ + ε)
    let T := fun j : ℕ => ρ^j * (-Δ - ε/2)
    (∀ᶠ j : ℕ in atTop,
      (∀ᶠ v in cofinite, F j v = Box.std) ∧ (∀ v, (F j v).UnitDet v) ∧
      (∀ v ∉ A, (F j v).Exact v) ∧
      ∃ (r : Place E → ℝ) (m : ℝ), HasMean r m ∧
        (∀ v, r (.fin v) ≤ (F j v).vol) ∧ (∀ v, r (.inf v) ≤ 0) ∧
        2*C + 2*ρ^j*Δ - ρ^j*ε/2 ≤ m) →
    (∀ᶠ j : ℕ in atTop, bad183 (F j) (R j) (T j) →
      H (line183 (F j) (R j)) ≤ L * ρ^j ∧
      ρ^j * (ε/4) < H (line183 (F j) (R j))) →
    (∀ᶠ j : ℕ in atTop, ∃ c : E, c ≠ 0 ∧ ∀ x ∈ rowBall183 (F j) (T j),
       c • x ∈ rowBall183 (F (j+1)) (R (j+1))) →
    ∃ gap : ℕ, ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧
      ∃ b : Basis (Fin 2) E (Row E), ∀ i, b i ∈ rowBall183 (F t) (R t) := by
  obtain ⟨C,hC⟩ := shortOrLine183 A hA
  refine ⟨C,?_⟩
  intro ρ Δ ε hρ hε F H L R T hvol hh hcarry
  let ok := fun j => ∃ b : Basis (Fin 2) E (Row E), ∀ i, b i ∈ rowBall183 (F j) (R j)
  have hfail : ∀ᶠ j : ℕ in atTop, ¬ok j → bad183 (F j) (R j) (T j) := by
    filter_upwards [hvol] with j h
    obtain ⟨h₁,h₂,h₃,r,m,hm,hf,hi,hcost⟩ := h
    exact (hC _ h₁ h₂ h₃ hm hf hi _ Δ ε
      (pow_pos (zero_lt_one.trans hρ) j) hε hcost).resolve_left
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 hfail
  refine run183 (C := L) hρ hε ok (fun j => line183 (F j) (R j)) H ?_
  filter_upwards [eventually_ge_atTop j₀,hh,hcarry] with j hj hh₁ hc
  intro hno
  have hb := hj₀ j hj hno
  obtain ⟨c,hc,hc'⟩ := hc
  exact ⟨(hh₁ hb).1,(hh₁ hb).2,fun hn =>
    persist183 hb (hj₀ (j+1) (Nat.le.step hj) hn) hc hc'⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.boxRun183
