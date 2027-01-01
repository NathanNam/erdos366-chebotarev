import SupplyStage
import CarryEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Change RealLocal
open OAI.NumberTheory.Transcendence.Arith Read366 Profile366 Fontaine93 Weighted93

def SideAt (A : ℤ) : Prop :=
  ∃ b : ℕ, ∀ M : ℕ, b ≤ M → M.Prime →
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
    Polynomial.IsSplittingField ℚ F (enlarged A M) → ∀ T : Slots F M, Reflection.SidePairs T

theorem side_iff (A : ℤ) : SideAt A ↔ AnalyticAt A := by
  simp only [SideAt,AnalyticAt,Reflection.null_iff_side]

def Geometry (A : ℤ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
    ∀ i : Idx, ∃ (C : ℝ) (a z : ℕ), 0 ≤ C ∧ 1 ≤ z ∧ ∀ j : ℕ, 1 ≤ j →
    ∃ m₀ : ℕ, ∀ M : ℕ, m₀ ≤ M → M.Prime →
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (e : F →ₐ[ℚ] ℂ) (Z u : F),
    Polynomial.IsSplittingField ℚ F (enlarged A M) →
    e Z = ζ → e u = R i →
    ∃ T : Slots F M, ∀ k : ℕ, 1 ≤ k →
    ∃ (m : ℕ) (H : ℝ), 1 ≤ H ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Even n →
      Stage T (1-u) (Z-Z^2*u) C H a z m j k n

theorem assemble {A : ℤ} (ha : SideAt A) (hg : Geometry A) : CarryAssembly A := by
  obtain ⟨b,hb⟩ := ha
  intro R hR ζ hz hn i
  obtain ⟨C,a,z,hc,ht,hj⟩ := hg R hR ζ hz hn i
  refine ⟨totalRate C a z,by unfold totalRate Sink.Exterior.charge; positivity,fun j hj' => ?_⟩
  obtain ⟨d,hd⟩ := hj j hj'
  refine ⟨max 385 (max b d),?_⟩
  intro M hm hp F ff nf gf e Z u hf hZ hu
  obtain ⟨hu₀,hm'⟩ := max_le_iff.mp hm
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm'
  obtain ⟨τ,hk⟩ := hd M hm₂ hp F e Z u hf hZ hu
  have side := hb M hm₁ hp F hf τ
  obtain ⟨B,hB,hS⟩ := stack_bound F
  refine ⟨τ,6*(a:ℝ)*(B*(2*(z:ℝ))^2),by positivity,fun k hk' => ?_⟩
  obtain ⟨m,H,hH,n₀,hrow⟩ := hk k hk'
  refine ⟨14*k*a*Module.finrank ℚ F*j,6113*z,z,m,H,hH,n₀,?_⟩
  intro n hn' hp' hev
  exact stage_family hf (by exact_mod_cast hu₀) side hp' ht hc hB hS (hrow n hn' hp' hev)

theorem from_batches (hc : LengthComparison)
    (ha : ∀ a : ℕ, 2^60 < a → a < 2^456 → SideAt (-(a:ℤ)))
    (hg : ∀ a : ℕ, 2^60 < a → a < 2^456 → Geometry (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_carries hc (fun a l u => (side_iff _).mp (ha a l u))
    (fun a l u => assemble (ha a l u) (hg a l u)) scan

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms side_iff
#print axioms assemble
#print axioms from_batches
