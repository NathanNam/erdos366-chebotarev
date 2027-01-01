import SK184Cold
import SK183BandCells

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


open WindowPrice Erdos366.Skeleton.ShortRows
open OAI.NumberTheory.Beal.NeutralSubstitution

/-- Cleared rows for one block, one conjugate and one frequency. -/
structure Sheet201 (E : Type) [Field E] [NumberField E] (I : Type) [Fintype I] where
  χ : Module.Basis I E (I → E)
  den : I → 𝓞 E
  num : I → I → 𝓞 E
  ne : ∀ i, den i ≠ 0
  eqn : ∀ i k, (num i k : E) = (den i : E) * χ i k

/-- One basis is reused by all prefix indices and batch coordinates. -/
abbrev Sheets201 (E : Type) [Field E] [NumberField E] (S : Type) (n m : ℕ) :=
  ∀ (h : Option S) (_ : Gal(E/ℚ)) (_ : Fin m), Sheet201 E (Idx n h)

/-- The denominator may be nontrivial only where the actual
local condition on this row permits a nonintegral entry. -/
def primes201 (b : Stage d) (s ρ : ℝ) : Finset Nat.Primes :=
  b.pr ∪ (finiteResonant183 d.mesh s ρ).toFinset

def shortSheet201 (b : Stage d) (h : Option S) (σ : Gal(E/ℚ)) (η ρ : ℝ) (j : ℕ)
    (R : Sheet201 E (Idx n h)) : Prop :=
  ∀ i,
    (∀ v : FinPlace E, v.resPrime ∉ primes201 d b (ρ^j) ρ → v.abv (R.den i : E) = 1) ∧
    (∀ p : Nat.Primes, ∀ v : PPlace E p.val,
      localRows d b.family d.mesh h σ (ρ^j) ρ p v (R.χ i)) ∧
    ∀ (τ : E →ₐ[ℚ] ℂ) l, ‖τ (R.χ i l)‖ ≤ Real.exp (ρ^j * (-delta d h + η))

variable (t : Option S → ℝ) (a : Plan d G) {m : ℕ} (R : Sheets201 E S n m)

abbrev index201 :=
  Fin a.A × Fin (batch G) × Gal(E/ℚ) × Fin m × (Σ h : Option S, Idx n h)

def rowWin201 (j : index201 d a (m := m)) : Win E (first d a).env where
  cut := .full a.out
  x z := ∑ k, (R j.2.2.2.2.1 j.2.2.1 j.2.2.2.1).num j.2.2.2.2.2 k *
    (j.2.2.1 • signalY184 d a (j.1,j.2.1,ShortRows.column n j.2.2.2.2.1 k) z)
  typed := by
    intro z w he
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [typedY184 d a (j.1,j.2.1,ShortRows.column n j.2.2.2.2.1 k) he]
  d := (R j.2.2.2.2.1 j.2.2.1 j.2.2.2.1).den j.2.2.2.2.2
  ne := (R j.2.2.2.2.1 j.2.2.1 j.2.2.2.1).ne j.2.2.2.2.2
  tau := 0
  nonneg := le_rfl

def top201 (j : index201 d a (m := m)) := a.floor j.1 + t j.2.2.2.2.1

def band201 {δ : ℝ} (hδ : 0 < δ) (k : Option S × Gal(E/ℚ) → Fin m → ℕ)
    (j : index201 d a (m := m)) : Band :=
  (logBand hδ (δ*k (j.2.2.2.2.1,j.2.2.1) j.2.2.2.1)).scale a.κ₀ a.pos

def wins201 {δ : ℝ} (hδ : 0 < δ) (k : Option S × Gal(E/ℚ) → Fin m → ℕ) :
    Test E (first d a).env :=
  ∑ j : index201 d a (m := m),
    Test.win (rowWin201 d a R j) (band201 d a hδ k j) (top201 d t a j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Sheet201
#print axioms Erdos366.Skeleton.Neutral.Sheets201
#print axioms Erdos366.Skeleton.Neutral.primes201
#print axioms Erdos366.Skeleton.Neutral.shortSheet201
#print axioms Erdos366.Skeleton.Neutral.index201
#print axioms Erdos366.Skeleton.Neutral.rowWin201
#print axioms Erdos366.Skeleton.Neutral.top201
#print axioms Erdos366.Skeleton.Neutral.band201
#print axioms Erdos366.Skeleton.Neutral.wins201
