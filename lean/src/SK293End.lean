import SK293Bound
import SK293Cycle
import SK292End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset
open scoped BigOperators
local notation "size[" n "]" => 2*((n:ℕ)+1)
variable {ω : ℂ} {n : ℕ}
set_option maxHeartbeats 7800000

theorem exact293 (hw : IsPrimitiveRoot ω size[n]) (c x u v h k z : ℂ)
    (hc : ‖c‖ < 1) (hx : ‖x‖ < 1) (hz : ‖z‖ ≤ 1) :
    let B := x*(star h-c*k)*(star k-c*h) - c*u*v
    let r := -c*x*z^2
    (∑ j : Fin size[n], extra292 c ((ω^j.val*z)^2*x)
      (ω^j.val*z*u) (ω^j.val*z*v) h k) / (size[n]:ℂ) =
        r^n*(z^2*B) / (1-r^(n+1)) := by
  intro B r
  have hr : ‖-c*x‖ < 1 := by
    rw [norm_mul,norm_neg]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx.le).trans_lt hc
  simp_rw [turn292]
  exact mean293 hw _ B _ _ hr hz

/-- Uniform in the initial rotation, the choice of primitive root and
all inputs with the displayed quadratic bound. -/
theorem uniform293 (c x : ℂ) (hc : ‖c‖ < 1) (hx : ‖x‖ < 1)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ ω : ℂ, IsPrimitiveRoot ω size[m] →
      ∀ u v h k z : ℂ, ‖z‖ ≤ 1 → ‖x*(star h-c*k)*(star k-c*h) - c*u*v‖ ≤ M →
       ‖(∑ j : Fin size[m], extra292 c ((ω^j.val*z)^2*x)
        (ω^j.val*z*u) (ω^j.val*z*v) h k) / (size[m]:ℂ)‖ < ε := by
  have hr : ‖-c*x‖ < 1 := by
    rw [norm_mul,norm_neg]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx.le).trans_lt hc
  filter_upwards [small293 _ hr M hε] with m hm
  intro ω hw u v h k z hz hb
  rw [exact293 hw c x u v h k z hc hx hz]
  exact hm z _ hz hb


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exact293
#print axioms Erdos366.Skeleton.Neutral.uniform293
