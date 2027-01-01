import AF21Rows
import U18ScalarBasis

namespace Erdos366.Fibres
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet Erdos366.Layer
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {ι : Type} {r m : ℕ}

open Erdos366.Diagonal Erdos366.Primary
variable (pos : ι → Fin m) (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E)

omit [IsGalois ℚ E] [NumberField E] in
theorem unit_taps (F : Coordinates p E r) (a : ι → Fin r → (prism p).R E)
    (z : Col ((prism p).R E) r) :
    corrected a F (fun _ => 1) z = rowMap a (F z) := by
  have he : taps (fun _ : Fin r => cutoff p ((prism p).R E) 1) z = z := by
    funext j
    change cutoff p ((prism p).R E) 1 * z j = z j
    rw [cutoff,bracket_identity,map_one,one_mul]
  change rowMap a (F (taps _ z)) = _
  rw [he]

omit [IsGalois ℚ E] in
theorem exact_graph (F : Coordinates p E r) (hx : Function.Injective X)
    (ha : ∀ i, Outer X (D i)) :
    ExactInputs pos (corrected (rowsOver p (graph pos X D)) F (fun _ => 1)) := by
  have h := graph_inputs pos X D ((prism p).const E) hx ha
  constructor
  · intro i j he z
    rw [unit_taps]
    exact h.same i j he (F z)
  · intro t
    obtain ⟨c,hc⟩ := h.full t
    refine ⟨F.symm c,fun j => ?_⟩
    rw [unit_taps,LinearEquiv.apply_symm_apply]
    exact hc j

end
end Erdos366.Fibres
