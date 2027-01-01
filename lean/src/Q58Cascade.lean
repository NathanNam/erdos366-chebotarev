import Q58Diagonal
namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

open scoped MatrixOrder ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}

variable {ds : List (Node E n)} {r : E → Matrix n n ℂ}

def constants : List (Node E n) → ℂ
  | [] => 0
  | d :: l => constants l + (star d.h ⬝ᵥ d.h - d.h ⬝ᵥ d.C *ᵥ d.h)

def residual (w : n → ℂ) (ds : List (Node E n)) (r : E → Matrix n n ℂ) (z : E) : ℂ :=
  (target w ds r z).gain - constants ds

omit [NormedSpace ℂ E] in
theorem origin_gain (w : n → ℂ) (hd : ∀ d ∈ ds, d.rot 0 = 0) :
    (run w 0 ds).gain = constants ds := by
  induction ds with
  | nil => rfl
  | cons d l ih =>
    have hl := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
    simp only [run,step,turned,hd d List.mem_cons_self,zero_mul,zero_mulVec,
      increment_zero,hl,constants]

variable {G K L : Matrix n n ℂ}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem node_constant (gp : G.PosDef) (ks : K.IsSymm)
    (pd : (G - Kᴴ * (G.map star)⁻¹ * K).PosDef)
    (gu : G = Uᴴ⁻¹ * U⁻¹) (gl : Lᴴ * L = G - Kᴴ * (G.map star)⁻¹ * K)
    (a : n → ℂ) (r : E → Matrix n n ℂ) :
    constants [from_factors r gp ks pd gu gl a] = star a ⬝ᵥ G *ᵥ a - a ⬝ᵥ K *ᵥ a := by
  rw [← node_zero gp gu,increment_zero]
  exact zero_add _

/-- Spectral 4266–4297 with fixed signal and noise. The holomorphic
function is the centered sum of the complex increments, not Q. -/
theorem cascade (w : n → ℂ) (disk torus : Set E)
    (hd : ∀ z ∈ disk, ∀ d ∈ ds, Admissible d.rot z) (hr : ∀ z ∈ disk, Admissible r z)
    (ht : ∀ z ∈ torus, ∀ d ∈ ds, (d.rot z)ᴴ * d.rot z = 1)
    (ht' : ∀ z ∈ torus, (r z)ᴴ * r z = 1) (hd0 : ∀ d ∈ ds, d.rot 0 = 0) :
    (∀ z ∈ disk, Safe w z ds ∧ Good (target w ds r z) ∧ Regular (target w ds r) z) ∧
    AnalyticOnNhd ℂ (residual w ds r) disk ∧ residual w ds r 0 = 0 ∧
    ∀ z ∈ torus, Q (target w ds r z).X (target w ds r z).W =
      (star w ⬝ᵥ w).re + (constants ds).re + (residual w ds r z).re := by
  have reg := fun z hz => target_regular w (hd z hz) (hr z hz)
  refine ⟨reg,?_,?_,?_⟩
  · intro z hz
    exact (reg z hz).2.2.2.2.sub analyticAt_const
  · exact sub_eq_zero.mpr (origin_gain w hd0)
  intro z hz
  rw [boundary_target w (ht z hz) (ht' z hz),residual,Complex.sub_re]
  abel


end
end Erdos366.Change
