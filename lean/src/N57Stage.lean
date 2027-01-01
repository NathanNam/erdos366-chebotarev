import N57AffVec
namespace Erdos366.Noise
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {ι E n : Type} [Fintype n] [DecidableEq n]

/-- Hold the noiseless node and the linear input matrix fixed.
A key picks one independent noise label for each input coordinate. -/
structure NoisyNode (ι E n : Type) [Fintype n] [DecidableEq n] where
  node : Node E n
  B : Matrix n n ℂ
  key : n → ι

def loadNode (d : NoisyNode ι E n) (x : ι → ℂ) : Node E n :=
  { d.node with h := d.node.h + d.B *ᵥ (x ∘ d.key) }

def loadNodes (ds : List (NoisyNode ι E n)) (x : ι → ℂ) : List (Node E n) :=
  ds.map fun d => loadNode d x

/-- For the source node the offset and its noise use the same matrix. -/
theorem load_from_factors {G K U L : Matrix n n ℂ} (r : E → Matrix n n ℂ)
    (gp : G.PosDef) (ks : K.IsSymm) (pd : (G - Kᴴ * (G.map star)⁻¹ * K).PosDef)
    (gu : G = Uᴴ⁻¹ * U⁻¹) (gl : Lᴴ * L = G - Kᴴ * (G.map star)⁻¹ * K)
    (a : n → ℂ) (k : n → ι) (x : ι → ℂ) :
    loadNode ⟨from_factors r gp ks pd gu gl a, U⁻¹, k⟩ x =
      from_factors r gp ks pd gu gl (a + x ∘ k) := by
  simp only [loadNode,from_factors,mulVec_add]

/-- The matrix is fixed, the vector is affine and the accumulated complex
increment is quadratic along a line varying a single noise coordinate. -/
def StageShape (s : ℂ → Stage n) : Prop :=
  (∃ X, ∀ z, (s z).X = X) ∧ AffineVec (fun z => (s z).W) ∧ Quad (fun z => (s z).gain)

variable {s : ℂ → Stage n}

omit [DecidableEq n] in
theorem shape_turn (R : Matrix n n ℂ) (hs : StageShape s) :
    StageShape (fun z => turned R (s z)) := by
  obtain ⟨⟨X,hx⟩,hw,hg⟩ := hs
  exact ⟨⟨R * X * Rᵀ, fun z => by simp only [turned,hx]⟩,affinevec_action R hw,hg⟩

theorem shape_step [DecidableEq ι] (d : NoisyNode ι E n) (x : ι → ℂ) (i : ι)
    (hs : StageShape s) : StageShape (fun z => step (loadNode d (Function.update x i z)) (s z)) := by
  obtain ⟨⟨X,hx⟩,hw,hg⟩ := hs
  have hh := affinevec_add (affinevec_const d.node.h)
    (affinevec_action d.B (affinevec_noise d.key x i))
  refine ⟨⟨squeeze d.node.T X d.node.C, fun z => ?_⟩,?_,?_⟩
  · simp only [step,loadNode,hx]
  · simp only [step,loadNode,hx]
    exact affinevec_action (d.node.T * (denom X d.node.C)⁻¹) (affinevec_shift X hw hh)
  · simp only [step,loadNode,hx]
    exact Quad.add hg (quad_increment d.node.C X hw hh)

end
end Erdos366.Noise
