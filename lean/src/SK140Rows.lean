import SK139DepthUse
import OAI.NumberTheory.Beal.Frobenius

/-! The two block types of the one-mark application. Spectral 8.6.
The completion is taken at the specified place of E, not an algebraic closure. -/
namespace Erdos366.Skeleton.ShortRows
noncomputable section
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Global366 Global366.SlotEnergy Global366.GainLink Global366.GainLink.Packet
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}

def size (n : ℕ) : Option S → ℕ
  | none => n+1
  | some _ => 1

abbrev Idx (n : ℕ) (h : Option S) := Fin (size n h)

def column (n : ℕ) : (h : Option S) → Idx n h → Coord n S
  | none, i => .inl i
  | some s, _ => .inr s

def orders (d : Presentation x y P S L n) (h : Option S)
    (g : Gal(E/ℚ)) (u : ℝ) (i : Idx n h) : ℕ :=
  finalOrders d.scalar n g u (column n h i)

def delta (d : Presentation x y P S L n) (h : Option S) : ℝ :=
  R (fun (g : Gal(E/ℚ)) u => ∑ i, orders d h g u i) /
    ((Module.finrank ℚ E : ℝ) * size n h)

/-- The common subdivision can refine the presentation mesh.
Only positive-order leading rows have to be constant on the open pieces. -/
def partition (d : Presentation x y P S L n) (D : Mesh) : Prop :=
  (∀ i, i ≤ d.mesh.N → ∃ j, j ≤ D.N ∧ d.mesh.z i = D.z j) ∧
  (∀ g h i, ∀ u : ℝ, 0 < u → (u < D.z 0 ∨ D.z D.N < u) → orders d h g u i = 0) ∧
  ∀ g m, m < D.N → ∀ u ∈ Set.Ioo (D.z m) (D.z (m+1)),
    ∀ v ∈ Set.Ioo (D.z m) (D.z (m+1)), ∀ h i,
      orders d h g u i = orders d h g v i ∧
        (0 < orders d h g u i → ∀ j : Idx n h,
          d.rows.finalRows g u (column n h i) (column n h j) =
          d.rows.finalRows g v (column n h i) (column n h j))

/-- i is the exponent of the first flag row. Its weight is w(i−n/2). -/
def weight (T : Family E) (n : ℕ) (h : Option S) (p : Nat.Primes)
    (v : PPlace E p.val) (i : Idx n h) : ℝ :=
  if h = none then (T p v).w * Real.log p.val * ((i.val : ℝ) - (n : ℝ)/2) else 0

def flagAt (T : Family E) (n : ℕ) (h : Option S) (p : Nat.Primes)
    (v : PPlace E p.val) (i j : Idx n h) : E :=
  let f := (T p v).f
  if h = none then SymStep.entry n i.val j.val (f.i : E) f.j f.k f.l else 1

def resonant (D : Mesh) (s ρ : ℝ) (p : Nat.Primes) (m : ℕ) : Prop :=
  m < D.N ∧ D.z m ≤ s / p.val ∧ ρ*s / p.val ≤ D.z (m+1)

/-- The two exceptional sets are eventually disjoint. The conditions on the
flag coefficients are imposed by absolute value, including at zero. -/
def localRows (d : Presentation x y P S L n) (T : Family E)
    (D : Mesh) (h : Option S) (σ : Gal(E/ℚ)) (s ρ : ℝ) (p : Nat.Primes) (v : PPlace E p.val)
    (χ : Idx n h → E) : Prop :=
  let w := weight T n h p v
  let A := algebraMap E v.place.Completion
  let g := (frob v.val)⁻¹ * σ
  ((∃ i, w i ≠ 0) → ∃ z : Idx n h → E,
    (∀ j, χ j = ∑ i, z i * σ (flagAt T n h p v i j)) ∧
    ∀ i, v.val.abv (z i) ≤ Real.exp (s * min (w i) (ρ * w i))) ∧
  (∀ m, resonant D s ρ p m →
    let u := (D.z m + D.z (m+1))/2
    let q := orders d h g u
    ∃ z : Idx n h → v.place.Completion, (∀ i, ‖z i‖ ≤ 1) ∧
      ∀ j, ‖A (χ j) - ∑ i, (if q i = 0 then 0 else
        z i * A (σ (d.rows.finalRows g u (column n h i) (column n h j))) /
          (p.val : v.place.Completion)^(q i))‖ ≤ 1) ∧
  ((∀ i, w i = 0) → (¬∃ m, resonant D s ρ p m) → ∀ j, v.val.abv (χ j) ≤ 1)

/-- Existence of an entire basis for a single band. A bound on every
embedding and coordinate is equivalent to the log-sup bound. -/
def atBand (d : Presentation x y P S L n) (T : Family E)
    (D : Mesh) (h : Option S) (σ : Gal(E/ℚ)) (η ρ : ℝ) (j : ℕ) : Prop :=
  let s := ρ^j
  ∃ χ : Module.Basis (Idx n h) E (Idx n h → E),
    ∀ i, (∀ p : Nat.Primes, ∀ v : PPlace E p.val, localRows d T D h σ s ρ p v (χ i)) ∧
      ∀ (τ : E →ₐ[ℚ] ℂ) l, ‖τ (χ i l)‖ ≤ Real.exp (s * (-delta d h + η))

def shortRows86 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ T : Family E, Wdata x y T → SlotStable x y T →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ D : Mesh, partition d D → ∀ (h : Option S) (σ : Gal(E/ℚ)) (η : ℝ), 0 < η →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, ∃ gap : ℕ,
      ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧ atBand d T D h σ η (Real.exp δ) t

end
end Erdos366.Skeleton.ShortRows
