import N57StageBound
namespace Erdos366.Noise
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped ComplexOrder
variable {ι E n : Type} [Fintype n] [DecidableEq n]

/-- One centered source signal and the chosen node factors. The noise
coordinates are distinct within this node. -/
structure CostNode (ι E n : Type) [Fintype n] [DecidableEq n] where
  rot : E → Matrix n n ℂ
  G : Matrix n n ℂ
  K : Matrix n n ℂ
  U : Matrix n n ℂ
  L : Matrix n n ℂ
  gp : G.PosDef
  ks : K.IsSymm
  pd : (G - Kᴴ * (G.map star)⁻¹ * K).PosDef
  gu : G = Uᴴ⁻¹ * U⁻¹
  gl : Lᴴ * L = G - Kᴴ * (G.map star)⁻¹ * K
  a : n → ℂ
  key : n → ι
  inj : Function.Injective key

def toNoisy (d : CostNode ι E n) : NoisyNode ι E n :=
  ⟨from_factors d.rot d.gp d.ks d.pd d.gu d.gl d.a, d.U⁻¹, d.key⟩

def nodes (ds : List (CostNode ι E n)) : List (NoisyNode ι E n) := ds.map toNoisy

/-- The real part of each summand, averaged over the signal, gives 2B.
The trace comes only from the Hermitian noise contribution. -/
def totalCost : List (CostNode ι E n) → ℂ
  | [] => 0
  | d :: ds => totalCost ds + (star d.a ⬝ᵥ d.G *ᵥ d.a - d.a ⬝ᵥ d.K *ᵥ d.a + d.G.trace)

theorem single_cost (d : CostNode ι E n) (x : ι → ℂ) :
    constants [loadNode (toNoisy d) x] =
      star (d.a + x ∘ d.key) ⬝ᵥ d.G *ᵥ (d.a + x ∘ d.key) -
        (d.a + x ∘ d.key) ⬝ᵥ d.K *ᵥ (d.a + x ∘ d.key) := by
  rw [toNoisy,load_from_factors,node_constant]

theorem cost_cons (d : CostNode ι E n) (ds : List (CostNode ι E n)) (x : ι → ℂ) :
    constants (loadNodes (nodes (d :: ds)) x) = constants (loadNodes (nodes ds) x) +
      (star (d.a + x ∘ d.key) ⬝ᵥ d.G *ᵥ (d.a + x ∘ d.key) -
        (d.a + x ∘ d.key) ⬝ᵥ d.K *ᵥ (d.a + x ∘ d.key)) := by
  rw [← single_cost d x]
  simp only [nodes,loadNodes,List.map_cons,constants,zero_add]

theorem score_origin [NormedAddCommGroup E] (L : Matrix n n ℂ) (k : n → ι)
    (ds : List (CostNode ι E n)) (r : E → Matrix n n ℂ)
    (hd : ∀ d ∈ nodes ds, d.node.rot 0 = 0) (x : ι → ℂ) :
    noisyScore L k (nodes ds) r 0 x =
      star (L *ᵥ (x ∘ k)) ⬝ᵥ L *ᵥ (x ∘ k) + constants (loadNodes (nodes ds) x) := by
  have hl := load_rot (nodes ds) (P := fun a => a 0 = 0) hd x
  exact congrArg (fun t => star (L *ᵥ (x ∘ k)) ⬝ᵥ L *ᵥ (x ∘ k) + t)
    (origin_gain (L *ᵥ (x ∘ k)) hl)

end
end Erdos366.Noise
