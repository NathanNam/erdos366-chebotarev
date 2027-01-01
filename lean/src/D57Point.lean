import D57Grid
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
  (η : ℝ) (f : E →+* ℂ) (i : κ) (a : ι → Letter (gridSize b ∘ pr))
  (t : (ι → ℂ) × ℂ)

/-- The two inequalities at 4498–4511, plus the strict norm condition,
symmetry and positivity of the norm inside the logarithm. -/
def AtPoint : Prop :=
    let m := gridSize b ∘ pr
    let w := fun j => symbol m ζ ∘ (a ∘ key j)
    let u := symbol m ζ ∘ (a ∘ k)
    let L := signals (fun i j => σ ∘ x i j) μ key hk bs
    let z₀ := alphabet m (f ∘ ζ) ∘ a
    let ev := MvPolynomial.eval₂ f (Option.elim' t.2 t.1)
    let y := ev ∘ outY e v x g s i w u
    let Z := (outZ v g s).map ev
    let v₀ := value (σ.comp (atPlace v).subtype) P t.1 t.2
    let N := weighted c b (entries e v x g s i w u P b) f t
    Z.IsSymm ∧ ‖secondScale c Z‖ < 1 ∧ v₀ ≠ 0 ∧
      Q (secondScale c Z) (firstScale c y) / 2 + Real.log ‖v₀‖ <
        (Hermite.ideal ρ L e k p i z₀ t.1 - (H ρ L e k p t.1).re)/2 + η/3 ∧
      0 < N ∧ Real.log N ≤ ceiling ρ L e k p η b i z₀ t

theorem bound_point {l : n → ℝ}
    (h : Valid ρ (tail p) bs e μ c σ v x l (η/6) g)
    (hb : 2 ≤ b) (hζ : ∀ j, IsPrimitiveRoot (ζ j) (gridSize b (pr j) - 1))
    (hf : f.comp s = σ) {M : ℝ} (hM : gate v g ≤ M) (ht : t ∈ region ρ M)
    (hr : (Fintype.card n : ℝ) * (1 + 2 * Real.log b) ≤ b * (η/3))
    (hlog : let v₀ := value (σ.comp (atPlace v).subtype) P t.1 t.2
            let L := signals (fun i j => σ ∘ x i j) μ key hk bs
            v₀ ≠ 0 ∧ |Real.log ‖v₀‖ + (H ρ L e k p t.1).re/2| < η/6) :
    AtPoint ρ bs e μ c σ v x key hk k p g b pr s ζ P η f i a t := by
  unfold AtPoint
  intro m w u L z₀ ev y Z v₀ N
  obtain ⟨hs,hn,hq⟩ := grid_score ρ bs e μ c σ v x key hk k p g b pr s ζ
    h hb hζ f hf i a hM ht
  have hi : f.comp (s.comp (atPlace v).subtype) = σ.comp (atPlace v).subtype := by
    rw [← RingHom.comp_assoc,hf]
  have ho := cost_ceiling c b y Z hb hs hn (v := v₀) hlog.1 hq hlog.2 hr
  have hpos : 0 < N := weighted_pos c b _ P (outY e v x g s i w u) (outZ v g s)
    _ f t hi hb hlog.1
  refine ⟨hs,hn,hlog.1,ho.1,hpos,?_⟩
  have he : Real.log N = cost c b y Z v₀ :=
    deform_cost _ P b (outY e v x g s i w u) (outZ v g s) _ f t.1 t.2 hi c
  rw [he]
  exact ho.2
end
end Erdos366.Score
