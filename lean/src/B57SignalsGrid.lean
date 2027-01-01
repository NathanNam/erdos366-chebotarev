import B57Signals
namespace Erdos366.Head
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise Erdos366.Chain
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [Fintype ι]
variable {κ J F S : Type} [Fintype J] [Field F] [Field S]

/-- The input and tail letters map to one alphabet under the extension embedding.
This identity alone needs no restrictions on the frequency orders. -/
theorem symbol_energy (x : κ → ℕ → n → F) (μ : ℕ → n → ℂ) (key : ℕ → n → ι)
    (hk : ∀ j, Function.Injective (key j)) (ρ : ι → ℝ) (bs : List (Link ι n))
    (T : Matrix n n ℂ) (e k : n → ι) (z : ι → ℂ)
    {σ : F →+* ℂ} (s : F →+* S) (f : S →+* ℂ) (hf : f.comp s = σ)
    (m : J → ℕ) (ζ : J → S) (q : κ) (p : ι → Letter m) :
    let y := fun q j => σ ∘ x q j
    let w := alphabet m (f ∘ ζ) ∘ p
    let a := tapped s (x q) (fun j => symbol m ζ ∘ (p ∘ key j))
    let u := symbol m ζ ∘ (p ∘ k)
    let d := state ρ T bs e μ z (fun j => f ∘ a j) (f ∘ u)
    Q d.X d.W = energy T k (family ρ (signals y μ key hk bs)) (rotateRow ρ e) z q w := by
  intro y w a u d
  have h₀ (t : F) : f (s t) = σ t := DFunLike.congr_fun hf t
  have ha : (fun j => f ∘ a j) = (fun j => y q j + w ∘ key j) := by
    funext j i
    simp only [y,w,a,tapped,Function.comp_apply,Pi.add_apply,map_add,h₀,symbol_eval]
  have hu : f ∘ u = w ∘ k := by
    funext i
    simp only [w,u,Function.comp_apply,symbol_eval]
  dsimp only [d]
  rw [ha,hu]
  exact signal_energy y μ key hk ρ bs q w T e k z

end
end Erdos366.Head

