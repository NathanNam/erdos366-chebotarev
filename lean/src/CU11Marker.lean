import CU11Factor
import CU11Rms
import CU11List
namespace Erdos366.MarkerFee
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open scoped Classical BigOperators
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Tensor
open Module Erdos366.FixedTaps WindowPrice
open Erdos366.BillIdentity Erdos366.PacketFamily
open Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.LeafScale
open Erdos366.ShadowGate Erdos366.RestoreGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {E X β K : Type} [Field E] [NumberField E]
    {G n q : ℕ} {A : Env X} {R₀ : K → List (Entry β E)}
    {tag : β → Sector} {c : β → ℝ} {ε ω M H w : ℝ}

/-- Only coordinates used by old markers need a height bound. -/
def Small (p : Plan A G tag c ε R₀ []) (H : ℝ) : Prop :=
  ∀ a, ∀ r ∈ R₀ a, ∀ (x : X) (i : Fin (batch G)) (σ : E →+* ℂ),
    ‖σ (p.coord a r.leaf x i)‖ ≤ Real.exp H

def Long (R₀ : K → List (Entry β E)) (w : ℝ) : Prop :=
  ∀ a, ∀ r ∈ R₀ a, w ≤ Real.log (r.hi/r.lo)

variable [Finite X] [Nonempty X]

/-- Uniform bounds for every occurrence in the actual list. The
coordinate is evaluated after the projection and automorphism. -/
theorem per_marker (p : Plan A G tag c ε R₀ []) (order : List K)
    (he : 0 ≤ ε) (hH : 0 ≤ H) (hw : 0 < w)
    (sizes : Small p H) (long : Long R₀ w)
    (sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
    (m : Mark E A) (hm : m ∈ p.marks order) :
    M * Real.exp G ≤ m.D.lo ∧ feeFactor m ≤ limit H w := by
  obtain ⟨a,z,rfl,hz⟩ := occurrence p order hm
  let r := z.val.1
  have hh := r.pos.trans_le r.order
  have hl := p.pos r.leaf
  have small : ∀ (σ : E →+* ℂ) x, ‖σ ((p.mark a z).f x)‖ ≤ Real.exp H := by
    intro σ x
    exact sizes a r hz x z.val.2 (σ.comp r.aut.toRingHom)
  have lower : M * Real.exp G ≤ (p.mark a z).D.lo :=
    (sep a r hz).2 _ ⟨le_rfl,(p.width a z.val z.property).le⟩
  refine ⟨lower,add_le_add ?_ (rms_bound (p.mark a z) hH small)⟩
  exact shape_bound (div_pos (mul_pos (mul_pos hl r.pos) (Real.exp_pos _))
    (mul_pos (mul_pos hl hh) (Real.exp_pos _))) hw
    (ratio_bound hl he r.pos hh (long a r hz))

/-- This already counts the copies of each marker at all batch
coordinates, with the full list of taps in front. -/
theorem fee_marks (p : Plan A G tag c ε R₀ []) (order : List K)
    (O : Test E A) (taps : O.Taps)
    (hω : 0 < ω) (hM : 0 < M) (he : 0 ≤ ε) (hH : 0 ≤ H) (hw : 0 < w)
    (sizes : Small p H) (long : Long R₀ w)
    (sep : ∀ a, ∀ r ∈ R₀ a, Earlier G M c ε r)
    (growth : Growth n G q ω tag ε R₀) :
    (O + tests (p.marks order)).fee ≤
      (order.length * (batch G:ℝ) * ω) * (G:ℝ)^(2*n) *
      (1/(M * Real.exp G)) * limit H w := by
  have hr := limit_nonneg hH hw
  refine (Erdos366.BillIdentity.fee_bound O taps (p.marks order)
    (mul_pos hM (Real.exp_pos G)) hr (per_marker p order he hH hw sizes long sep)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mass_marks p order hω growth) (by positivity)) hr

end
end Erdos366.MarkerFee
