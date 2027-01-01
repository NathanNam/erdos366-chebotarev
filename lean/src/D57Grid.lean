import D57Array
import D57Norm
namespace Erdos366.Score
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open Filter Topology
open Erdos366.Hermite
variable [Fintype ι] (ρ : ι → ℝ) (bs : List (Link ι n))
  (e : n → ι) (μ : ℕ → n → ℂ) (c : ℝ)
variable {κ F : Type} [Field F] [NumberField F]
  (σ : F →+* ℂ) (v : NumberField.FinitePlace F) (x : κ → ℕ → n → F)
variable (key : ℕ → n → ι) (hk : ∀ j, Function.Injective (key j))
  (k : n → ι) (p : n → ℝ)

variable (g : Plan ι n v) {J : Type} [Fintype J] (b : ℕ) (pr : J → Nat.Primes)
  {E : Type} [Field E] (s : F →+* E) (ζ : J → E)

/-- On the actual grid, the ideal score is the one in the averaged
bound for this same assignment. -/
theorem grid_score {l : n → ℝ} {d : ℝ} (h : Valid ρ (tail p) bs e μ c σ v x l d g)
    (hb : 2 ≤ b) (hζ : ∀ j, IsPrimitiveRoot (ζ j) (gridSize b (pr j) - 1))
    (f : E →+* ℂ) (hf : f.comp s = σ) (i : κ) (a : ι → Letter (gridSize b ∘ pr))
    {M : ℝ} (hM : gate v g ≤ M) {t : (ι → ℂ) × ℂ} (ht : t ∈ region ρ M) :
    let m := gridSize b ∘ pr
    let w := fun j => symbol m ζ ∘ (a ∘ key j)
    let u := symbol m ζ ∘ (a ∘ k)
    let L := signals (fun i j => σ ∘ x i j) μ key hk bs
    let z₀ := alphabet m (f ∘ ζ) ∘ a
    let ev := MvPolynomial.eval₂ f (Option.elim' t.2 t.1)
    let y := ev ∘ outY e v x g s i w u
    let Z := (outZ v g s).map ev
    Z.IsSymm ∧ ‖secondScale c Z‖ < 1 ∧
      |Q (secondScale c Z) (firstScale c y) / 2 -
        Hermite.ideal ρ L e k p i z₀ t.1 / 2| < d := by
  intro m w u L z₀ ev y Z
  have hm : ∀ j, 4 ≤ m j := factor_lower_bound (m := m) hb
    (fun j => (grid_size_least b (pr j)).2.1)
  have hs := unit_score ρ (tail p) bs e μ c σ v x g s i w u h f hf
    (fun j r => symbol_norm m ζ f (a (key j r)) hm hζ)
    (fun r => symbol_norm m ζ f (a (k r)) hm hζ) hM (torus_subset ρ ht.1) ht.2
  have he := symbol_energy x μ key hk ρ bs (tail p) e k t.1 s f hf m ζ i a
  refine ⟨hs.1,hs.2.1,?_⟩
  unfold Hermite.ideal
  rw [← show _ = energy (tail p) k (family ρ L) (rotateRow ρ e) t.1 i z₀ from he]
  exact hs.2.2
end
end Erdos366.Score
