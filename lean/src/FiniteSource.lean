import ScanSlack

/-! A finite parameter budget for the full 24-mark formulation.
This module does not construct rows or prove their analytic estimates. -/
namespace Global366.SlotEnergy.FiniteSource
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 3100

def degree : ℕ := 2^256

theorem valid : 0 < degree ∧ Even degree := by
  unfold degree
  exact ⟨by positivity, ⟨2^255, by norm_num⟩⟩

/-- The rounding error allowance for one of the two carry sums. -/
def carry : ℝ := 6 * 2^(71+88+28) * 2^256 / 2^2000

def disp : ℝ := 6 * 2 * 16 * 4 * 2^30 / 2^256 + carry
def res : ℝ := 6 * 2 * 32 * 64 * 2^30 / 2^64 + carry
def arch : ℝ :=
  2 / (4 * 16^2) + (6 * 32 * 2^12 * 193 * 16 * 6 * 64) / 2^60
def met : ℝ := (6 * 2^(71+88+12+70)) / 2^256 + 1/1000

theorem arithmetic :
    disp + res + arch + met + 6*0.0039725 < 0.026974 := by
  norm_num [disp,res,arch,met,carry]

theorem budget :
    disp + res + arch + met < degreeBudget 0.0514157 degree := by
  have h := degree_budget_gt 0.0514157 degree valid.1
  linarith only [arithmetic,h]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {x y : K}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

def scale (F : Type) [Field F] [NumberField F] : ℝ :=
  Module.finrank ℚ F * Orders.J degree

/-- Four separate bounds on the actual computed errors. -/
structure Fits (d : Presentation x y P S L degree) : Prop where
  regular : d.Regular
  dispersion_le :
    dispersion d.data (Module.finrank ℚ K) (fieldDisc K) ≤ disp * scale K
  residue_le :
    residue d.data (Module.finrank ℚ K) (fieldDisc K) ≤ res * scale K
  arch_le :
    archError d.data (target K degree) ≤ arch * scale K
  metric_le :
    metricError d.data (metricInfinity x y degree (fun _ _ _ => 0)) ≤ met * scale K

theorem packet {d : Presentation x y P S L degree} (h : Fits d) :
    HasDegreePacket x y 0.0514157 := by
  refine ⟨degree,valid.1,valid.2,P,S,L,‹_›,‹_›,‹_›,d,h.regular,?_⟩
  have hs : 0 ≤ scale K := by unfold scale Orders.J; positivity
  have hsum := add_le_add (add_le_add (add_le_add h.dispersion_le h.residue_le)
    h.arch_le) h.metric_le
  rw [← add_mul, ← add_mul, ← add_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right budget.le hs)

/-- This permits an auxiliary field extension. No splitting-field restriction. -/
def Assembly (A : ℤ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
        (e : F →ₐ[ℚ] ℂ) (Z : F) (U : Idx → F),
          e Z = ζ ∧ (∀ i, e (U i) = R i) ∧
          ∀ i, ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
            (d : Presentation (1-U i) (Z-Z^2*U i) P S L degree), Fits d

theorem cover {A : ℤ} (h : Assembly A) : DegreeCover A 0.0514157 := by
  intro R hR ζ hz hn
  obtain ⟨F,k,f,g,e,Z,U,hZ,hU,hd⟩ := h R hR ζ hz hn
  refine ⟨F,k,f,g,e,Z,U,hZ,hU,fun _ => 0.0514157,fun _ => by norm_num,?_,?_⟩
  · norm_num [Idx]
  · intro i
    obtain ⟨P,S,L,p,s,l,d,h⟩ := hd i
    exact packet h

theorem original (hc : LengthComparison)
    (ha : ∀ a : ℕ, 2^60 < a → a < 2^456 → Assembly (-(a:ℤ)))
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  degree_uniform_solution hc (fun a low high => cover (ha a low high)) scan

end
end Global366.SlotEnergy.FiniteSource
#print axioms Global366.SlotEnergy.FiniteSource.arithmetic
#print axioms Global366.SlotEnergy.FiniteSource.original
