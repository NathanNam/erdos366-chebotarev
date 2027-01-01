import D57Plan
namespace Erdos366.Score
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)
  (bs : List (Link ι n)) (e : n → ι) (μ : ℕ → n → ℂ) (c : ℝ)

variable {κ F : Type} [Field F] [NumberField F]
  (σ : F →+* ℂ) (v : NumberField.FinitePlace F) (x : κ → ℕ → n → F)
variable (g : Plan ι n v) {E : Type} [Field E] (s : F →+* E)
  (i : κ) (w : ℕ → n → E) (u : n → E)

def outY : n → MvPolynomial (Option ι) E :=
  let t := s.comp (atPlace v).subtype
  makeY t e g.B (poly t (tapped s (x i) w) (reflected s g.τ (x i) w) u g.ps) g.r

def outZ : Matrix n n (MvPolynomial (Option ι) E) :=
  makeZ (s.comp (atPlace v).subtype) g.Z

def entries [Algebra ℚ E] (P : MvPolynomial ι (atPlace v)) (b : ℕ) :=
  Hermite.deform (s.comp (atPlace v).subtype) P b
    (outY e v x g s i w u) (outZ v g s)

/-- The original power array on every input, including any choice of letters. -/
theorem specializes [Algebra ℚ E] {l : n → ℝ} {d : ℝ}
    (h : Valid ρ T bs e μ c σ v x l d g) (P : MvPolynomial ι (atPlace v))
    (b : ℕ) (j : n → Fin (b^2)) :
    atOne (entries e v x g s i w u P b j) =
      ∏ k, (MvPolynomial.X (e k) * original (tapped s (x i) w) u (bs.map Link.e) k) ^
        (j k).val := by
  have hq := head_one (s.comp (atPlace v).subtype) e (tapped s (x i) w)
    (reflected s g.τ (x i) w) u g.ps g.B g.r g.Z P b j
  rw [prepared_edges ρ T h.hp] at hq
  exact hq

/-- Every unit input with a compatible embedding enjoys the same tolerance. -/
theorem unit_score {l : n → ℝ} {d : ℝ} (h : Valid ρ T bs e μ c σ v x l d g)
    (f : E →+* ℂ) (hf : f.comp s = σ)
    (hw : ∀ j k, ‖f (w j k)‖ = 1) (hu : ∀ k, ‖f (u k)‖ = 1)
    {M : ℝ} (hM : gate v g ≤ M) {z : ι → ℂ} (hz : z ∈ disk ρ)
    {D : ℂ} (hd : ‖D‖ ≤ Real.exp (-M)) :
    let ev := MvPolynomial.eval₂ f (Option.elim' D z)
    let a := tapped s (x i) w
    let t := state ρ T bs e μ z (fun j => f ∘ a j) (f ∘ u)
    let y := ev ∘ outY e v x g s i w u
    let Z := (outZ v g s).map ev
    Z.IsSymm ∧ ‖Hermite.secondScale c Z‖ < 1 ∧
    |Q (Hermite.secondScale c Z) (Hermite.firstScale c y) / 2 - Q t.X t.W / 2| < d := by
  intro ev a t y Z
  have hi := (input_vectors h.hc s f hf (x i) w u h.hh (h.hx i) hw hu).2
  have hfit := h.hf s i w u
  have hn := hfit.2.2.2 f hf hw hu M hM z hz D hd
  have hs : Z.IsSymm := hfit.2.2.1.map ev
  exact ⟨hs,h.ht z hz _ _ hi y Z hs hn⟩
end
end Erdos366.Score
