import SK211Lift
import SK211WTaps
import SK211Away
import SK211Block
import SK211HJet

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


open ShortRows

omit [IsGalois ℚ E] in
/-- Evaluate the conjugated cleared row without moving the selected
pole coefficient into the integral alphabet. -/
theorem poleSignal211 {I : Type} [Fintype I] (σ : Gal(E/ℚ))
    (M : 𝓞 E) (B X : I → 𝓞 E) (R : I → E)
    (hB : ∀ c, (B c : E) = M * R c) :
    ((σ • (∑ c, B c * X c) : 𝓞 E) : E) =
      σ (M : E) * ∑ c, σ (R c) * ((σ • X c : 𝓞 E) : E) := by
  change σ ((∑ c, B c * X c : 𝓞 E) : E) =
    σ (M : E) * ∑ c, σ (R c) * σ (X c : E)
  push_cast
  simp only [map_sum,map_mul,hB,mul_assoc,Finset.mul_sum]

variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
    (v : FinPlace E) (Z : ScaledModel v a.κ₀) (z : ℝ)
    {W : World Z.series} {x : W.Val (fun _ => (first d a).Ω)}

/-- Produce precisely one active-pole witness in the physical band
from the restricted arithmetic reading and the clearing equation.
Its floor tap is extracted from the actual assignment. -/
theorem pole211 (hx : W.Sees (((plain d b t U a l).scale z).read Z) x)
    (α : Fin a.A) (r : Fin (batch G)) (h : Option S) (σ : Gal(E/ℚ)) (D : Band)
    (k : Idx n h) (u₀ : ℝ) (M₀ : 𝓞 E) (B : Coord n S → 𝓞 E)
    (hM : v.abv (σ (M₀ : E)) = 1)
    (hB : ∀ c, (B c : E) = M₀ *
      d.rows.finalRows ((frob v)⁻¹ * σ) u₀ (column n h k) c)
    {e u w : ℝ} {q N prec root : ℕ}
    (hv : v.abv (discr E) = 1) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ prec) (hs : prec < root)
    (ha : 0 ≤ z*(a.floor α + t h)) (hz : 0 ≤ e) (hu : 0 < u)
    (hl : u ≤ D.lo / v.resPrime.val) (hh : D.hi / v.resPrime.val ≤ w)
    (hcost : (q:ℝ)*Real.log v.resPrime.val ≤ e * D.lo)
    (hf : D.hi * (z*(a.floor α + t h)) + (q:ℝ)*Real.log v.resPrime.val ≤
      Erdos366.Rho.top v.resPrime N prec root)
    (he : w*(z*(a.floor α + t h)+e) ≤ Erdos366.Rho.top v.resPrime N prec root)
    (hp : HasCell211 Z a.out ((frob v)⁻¹ * σ) q prec root u w (z*(a.floor α + t h)+e) W
      (fun j ω => ∑ c : Idx n h, B (column n h c) *
        signalY184 d a (α,r,column n h c) (x j ω))) :
    ∃ (M : E) (Y : W.Val (fun _ => 𝓞 E)), v.abv M = 1 ∧
      (∀ j ω, (Y j ω : E) = M * ∑ c : Idx n h,
        σ (d.rows.finalRows ((frob v)⁻¹ * σ) u₀ (column n h k) (column n h c)) *
        ((σ • signalY184 d a (α,r,column n h c) (x j ω) : 𝓞 E) : E)) ∧
      Z.RealizesProfile W (.full a.out)
        ((D.scale a.κ₀ a.pos).lid 0 (z*(a.floor α + t h))
          (a.κ₀ * q * Real.log v.resPrime.val)) Y := by
  let X (c : Idx n h) := signalY184 d a (α,r,column n h c)
  let F (c : Idx n h) := B (column n h c)
  let f (ω : (first d a).Ω) := ∑ c : Idx n h, F c * X c ω
  have ht : (first d a).env.Typed a.out f := by
    intro ω ω' hω
    exact Finset.sum_congr rfl fun c _ =>
      congrArg (F c * ·) (typedY184 d a (α,r,column n h c) hω)
  refine ⟨σ (M₀ : E),fun j ω => σ • f (x j ω),hM,?_,?_⟩
  · intro j ω
    exact poleSignal211 σ M₀ F (fun c => X c (x j ω))
      (fun c => d.rows.finalRows ((frob v)⁻¹ * σ) u₀ (column n h k) (column n h c))
      (fun c => hB _)
  · exact lift211 Z a.out f ht σ D a.pos hv hq hn hr hs ha hz hu hl hh hcost hf he
      hx.assigns (blockTap211 d b t U a l Z z hx α r h F) hp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.poleSignal211
#print axioms Erdos366.Skeleton.Neutral.pole211
