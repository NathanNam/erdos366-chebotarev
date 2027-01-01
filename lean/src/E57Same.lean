import N57Signal
namespace Erdos366.Edge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Matrix Erdos366.Change Erdos366.Noise
variable {ι E n S : Type} [Fintype n] [DecidableEq n]

/-- Pair the nodes in order, leaving their translations free. -/
def Same (ds ds' : List (Node E n)) : Prop :=
  List.Forall₂ (fun d e => d.rot = e.rot ∧ d.C = e.C ∧ d.T = e.T) ds ds'

/-- Spectral 4353–4355. The matrix is unaffected by simultaneous
changes to every translated input and the entire tail vector. -/
theorem same_run (w w' : n → ℂ) (z : E) {ds ds' : List (Node E n)}
    (h : Same ds ds') : (run w z ds).X = (run w' z ds').X := by
  unfold Same at h
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    obtain ⟨hr,hc,ht⟩ := hd
    simp only [run,step,turned,hr,hc,ht,ih]

theorem same_unloaded (ds : List (NoisyNode ι E n)) (x : ι → ℂ) :
    Same (loadNodes ds x) (ds.map NoisyNode.node) := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih => exact .cons ⟨rfl,rfl,rfl⟩ ih

theorem unloaded_X (ds : List (NoisyNode ι E n)) (x : ι → ℂ) (z : E) (w w' : n → ℂ) :
    (run w z (loadNodes ds x)).X = (run w' z (ds.map NoisyNode.node)).X :=
  same_run w w' z (same_unloaded ds x)

variable [Fintype ι] (ρ : ι → ℝ) (l : List (SignalNode ι S n))

theorem same_loaded (s t : S) (x y : ι → ℂ) :
    Same (loadNodes (nodes (family ρ l s)) x) (loadNodes (nodes (family ρ l t)) y) := by
  induction l with
  | nil => exact .nil
  | cons d l ih => exact .cons ⟨rfl,rfl,rfl⟩ ih

/-- One suffix matrix for all simultaneous choices of signal, noise
and tail. This applies directly to the inputs in Phase.loaded_run. -/
theorem loaded_X (s t : S) (x y z : ι → ℂ) (w w' : n → ℂ) :
    (run w z (loadNodes (nodes (family ρ l s)) x)).X =
      (run w' z (loadNodes (nodes (family ρ l t)) y)).X :=
  same_run w w' z (same_loaded ρ l s t x y)

end
end Erdos366.Edge

