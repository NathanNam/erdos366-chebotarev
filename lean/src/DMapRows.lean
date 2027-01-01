import DMapWindow
import OAI.NumberTheory.Beal.Frobenius

/-! The fixed field is supplied by a chosen lift, and the mesh is a
common refinement with the cutoff and mark intervals. Definitions only. -/
namespace Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

def frobWeight (σ : Aut F) (p : Nat.Primes) : ℝ :=
  ∑ v : PPlace F p.val, if frob v.val = σ then v.place.weight else 0

/-- Restrict labels by U. Only fixed-field control, no uniformity in a or M.
The upper endpoint is free. o(1/G) survives the O(G) old marker types. -/
def OldDensity (U : Set (Aut F)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ G : ℕ, G₀ ≤ G → ∀ σ ∈ U, ∀ l b : ℝ,
    Real.exp (G/2:ℝ) ≤ l → l ≤ b →
    |(∑' p : Nat.Primes, if l ≤ p.val ∧ (p.val:ℝ) ≤ b then
          Real.log p.val / p.val * frobWeight σ p else 0)
      - Real.log (b/l) / (Module.finrank ℚ F : ℝ)| ≤ ε / G

/-- At a fixed band only the label φ_v⁻¹σ is sampled. -/
def resonant (D : Mesh) (s ρ : ℝ) (p : Nat.Primes) (j : ℕ) : Prop :=
  j < D.N ∧ D.z j ≤ s / p.val ∧ ρ * s / p.val ≤ D.z (j+1)

def pole (D : Mesh) (f : Profile (Aut F)) (σ : Aut F)
    (s ρ : ℝ) (p : Nat.Primes) (v : PPlace F p.val) : ℕ :=
  ∑ j ∈ Finset.range D.N, if resonant D s ρ p j then
    f ((frob v.val)⁻¹ * σ) (D.z j) else 0

def poleSum (D : Mesh) (f : Profile (Aut F)) (σ : Aut F) (s ρ : ℝ) : ℝ :=
  ∑' p : Nat.Primes, Real.log p.val *
    ∑ v : PPlace F p.val, v.place.weight * pole D f σ s ρ p v

/-- Eq. Dprime, only the selected mesh and profile, with the two limits in order. -/
def PoleCount (D : Mesh) (f : Profile (Aut F)) (σ : Aut F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      let s := Real.exp δ ^ j
      |poleSum D f σ s (Real.exp δ) / s - R f / (Module.finrank ℚ F : ℝ)| ≤ ε

def Short (u : F) (bound : ℝ) : Prop :=
  ∀ τ : F →ₐ[ℚ] ℂ, ‖τ u‖ ≤ Real.exp bound

def Often (ok : ℝ → ℝ → Prop) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∃ B : ℕ, ∀ j : ℕ, 0 < j → ∃ m : ℕ, j ≤ m ∧ m ≤ j+B ∧
      ok (Real.exp δ ^ m) (Real.exp δ)

def ScalarRows (D : Mesh) (f : Profile (Aut F)) (σ : Aut F) : Prop :=
  ∀ η : ℝ, 0 < η → Often fun s ρ => ∃ u : F, u ≠ 0 ∧
    Short u (s * (-(R f / (Module.finrank ℚ F : ℝ)) + η)) ∧
    ∀ p : Nat.Primes, ∀ v : PPlace F p.val,
      v.val.abv u ≤ (p.val:ℝ) ^ pole D f σ s ρ p v

def markOrder (F : Type) [Field F] [NumberField F] : Profile (Aut F) :=
  fun _ t => orderAt (1/t)

def offsetOrder (F : Type) [Field F] [NumberField F] (n : ℕ) : Profile (Aut F) :=
  fun _ t => Orders.offset n (orderAt (1/t)) (Trace.cut 192 t).toNat

def lineOrder (x y u w : F) : Profile (Aut F) :=
  fun g t => if u*g.symm y = w*g.symm x then orderAt (1/t) else 0

/-- The sign convention is +w/2 for the α coefficient and −w/2 for β.
At weighted places the flag is integral unimodular. At other places,
the coefficient c is only a witness at that place. -/
def rankRow (D : Mesh) (x y : F) (W : Family F) (σ : Aut F)
    (s ρ η : ℝ) (u w : F) : Prop :=
  let h := s * (-(R (markOrder F) / (2 * Module.finrank ℚ F : ℝ)) + η)
  Short u h ∧ Short w h ∧ ∀ p : Nat.Primes, ∀ v : PPlace F p.val,
    let t := W p v
    let ω := t.w * Real.log p.val
    let g := (frob v.val)⁻¹ * σ
    let q := pole D (markOrder F) σ s ρ p v
    if t.w ≠ 0 then
      v.val.abv (u * t.f.l - w * t.f.k) ≤ Real.exp (s*ω/2) ∧
      v.val.abv (w * t.f.i - u * t.f.j) ≤ Real.exp (-(ρ*s*ω/2))
    else if q = 0 then v.val.abv u ≤ 1 ∧ v.val.abv w ≤ 1
    else ∃ c : F, v.val.abv c ≤ (p.val:ℝ)^q ∧
      v.val.abv (u - c * σ (g.symm x)) ≤ 1 ∧ v.val.abv (w - c * σ (g.symm y)) ≤ 1

/-- Require simultaneous offset and rank-two witnesses on a good band.
Different labels need not have intersecting good-band sets. -/
def SymRows (D : Mesh) (x y : F) (W : Family F) (n : ℕ) (σ : Aut F) : Prop :=
  ∀ η : ℝ, 0 < η → Often fun s ρ =>
    ∃ u w r t b : F, u*t-w*r ≠ 0 ∧ b ≠ 0 ∧
      rankRow D x y W σ s ρ η u w ∧ rankRow D x y W σ s ρ η r t ∧
      Short b (s * (-(R (offsetOrder F n) / (Module.finrank ℚ F : ℝ)) + η)) ∧
      ∀ p : Nat.Primes, ∀ v : PPlace F p.val,
        v.val.abv b ≤ (p.val:ℝ)^pole D (offsetOrder F n) σ s ρ p v

/-- Select a common refinement including all profile endpoints.
Additional cuts for the chosen bases may be inserted. -/
def RowMesh (d : Presentation x y P S L n) (D : Mesh) : Prop :=
  D.Step (markOrder F) ∧ D.Step (offsetOrder F n) ∧
    (∀ j, D.Step (d.scalar j)) ∧ (∀ j l, D.Step (indicator d.marked j l))

def SelectedRows (d : Presentation x y P S L n) (W : Family F) (D : Mesh) : Prop :=
  ∀ σ : Aut F, SymRows D x y W n σ ∧ ∀ j, ScalarRows D (d.scalar j) σ

def SelectedCounts (d : Presentation x y P S L n) (D : Mesh) : Prop :=
  ∀ σ : Aut F, PoleCount D (markOrder F) σ ∧ PoleCount D (offsetOrder F n) σ ∧
    (∀ j, PoleCount D (d.scalar j) σ) ∧
    ∀ u w : F, u ≠ 0 ∨ w ≠ 0 → PoleCount D (lineOrder x y u w) σ

#check frob_spec
#check OldDensity
#check SelectedCounts
#check RowMesh
#check SelectedRows
end
end Erdos366.DMap
