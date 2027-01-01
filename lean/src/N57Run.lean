import N57Stage
namespace Erdos366.Noise
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {ι E n : Type} [Fintype n] [DecidableEq n]

variable (L : Matrix n n ℂ) (k : n → ι) (ds : List (NoisyNode ι E n))
    (r : E → Matrix n n ℂ) (z : E)

/-- The holomorphic-in-phase expression for Spectral 4290–4312 with one
noise per selected label. The real part on the torus is the score. -/
def noisyScore (L : Matrix n n ℂ) (k : n → ι) (ds : List (NoisyNode ι E n))
    (r : E → Matrix n n ℂ) (z : E) (x : ι → ℂ) : ℂ :=
  let w := L *ᵥ (x ∘ k)
  star w ⬝ᵥ w + (target w (loadNodes ds x) r z).gain

theorem shape_run [DecidableEq ι] (i : ι) (x : ι → ℂ) :
    StageShape (fun t => run (L *ᵥ (Function.update x i t ∘ k)) z
      (loadNodes ds (Function.update x i t))) := by
  induction ds with
  | nil =>
    exact ⟨⟨0,fun _ => rfl⟩,affinevec_action L (affinevec_noise k x i),quad_const 0⟩
  | cons d l ih =>
    exact shape_step d x i (shape_turn (d.node.rot z) ih)

theorem separate_score [DecidableEq ι] : Separate (noisyScore L k ds r z) := by
  intro i x
  have hw := affinevec_action L (affinevec_noise k x i)
  exact Quad.add (quad_pair (affinevec_star hw) hw) (shape_run L k ds z i x).2.2

theorem load_rot {P : (E → Matrix n n ℂ) → Prop}
    (hd : ∀ d ∈ ds, P d.node.rot) (x : ι → ℂ) : ∀ d ∈ loadNodes ds x, P d.rot := by
  intro d h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact hd a ha

theorem score_boundary (hd : ∀ d ∈ ds, (d.node.rot z)ᴴ * d.node.rot z = 1)
    (hr : (r z)ᴴ * r z = 1) (x : ι → ℂ) :
    (noisyScore L k ds r z x).re = Q (target (L *ᵥ (x ∘ k)) (loadNodes ds x) r z).X
      (target (L *ᵥ (x ∘ k)) (loadNodes ds x) r z).W := by
  have hu := load_rot ds (P := fun a => (a z)ᴴ * a z = 1) hd x
  rw [boundary_target _ hu hr]
  exact Complex.add_re _ _

end
end Erdos366.Noise
