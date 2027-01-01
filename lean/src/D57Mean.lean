import D57Point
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

variable [Fintype κ] [DecidableEq ι]
variable (g : Plan ι n v) {J : Type} [Fintype J] (b : ℕ) (pr : J → Nat.Primes)
  {E : Type} [Field E] (s : F →+* E) (ζ : J → E)
variable [Algebra ℚ E] (P : MvPolynomial ι (atPlace v))
  (η : ℝ) (f : E →+* ℂ)
variable [DecidableEq J] (M : ℝ)

theorem rmean_mono {S : Type} [Fintype S] {a b : S → ℝ} (h : ∀ i, a i ≤ b i) :
    rmean a ≤ rmean b :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

def logEntry (i : κ) (a : ι → Letter (gridSize b ∘ pr)) (t : (ι → ℂ) × ℂ) :=
  let m := gridSize b ∘ pr
  let w := fun j => symbol m ζ ∘ (a ∘ key j)
  let u := symbol m ζ ∘ (a ∘ k)
  Real.log (weighted c b (entries e v x g s i w u P b) f t)

/-- Spectral 4076–4084. A continuous upper bound at every assignment,
and simultaneous averages of the actual log norms and their bounds. -/
def AtGrid : Prop :=
  let L := signals (fun i j => σ ∘ x i j) μ key hk bs
  let V := alphabet (gridSize b ∘ pr) (f ∘ ζ)
  let maj := fun i a => ceiling ρ L e k p η b i (V ∘ a)
  (∀ i a, ContinuousOn (maj i a) (region ρ M)) ∧
  ∀ t ∈ region ρ M,
    (∀ i a, AtPoint ρ bs e μ c σ v x key hk k p g b pr s ζ P η f i a t) ∧
    rmean (fun i => rmean fun a => logEntry e c v x key k g b pr s ζ P f i a t)
      ≤ rmean (fun i => rmean fun a => maj i a t) ∧
    rmean (fun i => rmean fun a => maj i a t)
      ≤ b * ((∑ j, p j)/2 + (L.map nodeB).sum + η)

theorem grid_bound
    (hpt : ∀ t ∈ region ρ M, ∀ i a, AtPoint ρ bs e μ c σ v x key hk k p g b pr s ζ P η f i a t)
    (hm : let L := signals (fun i j => σ ∘ x i j) μ key hk bs
          let V := alphabet (gridSize b ∘ pr) (f ∘ ζ)
          ∀ t ∈ region ρ M, rmean (fun i => rmean fun a =>
            ceiling ρ L e k p η b i (V ∘ a) t) ≤ b * ((∑ j, p j)/2 + (L.map nodeB).sum + η)) :
    AtGrid ρ bs e μ c σ v x key hk k p g b pr s ζ P η f M := by
  unfold AtGrid
  intro L V maj
  refine ⟨fun i a => ceiling_cont ρ L e k p η b i (V ∘ a) M,?_⟩
  intro t ht
  refine ⟨hpt t ht,?_,hm t ht⟩
  exact rmean_mono fun i => rmean_mono fun a => (hpt t ht i a).2.2.2.2.2
end
end Erdos366.Score
