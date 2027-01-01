import R59Body

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane} {k : ℕ} {h : D → Fin (k+1)}
variable {X Y : Type}
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices.Torus Erdos366.Prices.Other Erdos366.Prices.Laws
open Erdos366.Prices.LocalCost NumberField
local notation "Qbar" => AlgebraicClosure ℚ

variable {ν : Type} {S : D → X → MvPolynomial ν K} {i : K →+* Qbar}
variable {L : Layout Plane X} {H : Family ν Qbar} {w : ν → ℝ}
variable {e t r C : ℝ}
open Erdos366.Prices.Cut

def torus (t : ℝ) (p : Present K (D × X) ν) : Set (Option ν → ℂ) :=
  { z | ∀ j, ‖z j‖ = Real.exp ((t⁻¹ • ∑ a, p.mass a • p.u a) j) }

theorem compact_torus (t : ℝ) (p : Present K (D × X) ν) :
    IsCompact (torus t p) := by
  let r := fun j => Real.exp ((t⁻¹ • ∑ a, p.mass a • p.u a) j)
  have he : torus t p = Set.univ.pi (fun j => Metric.sphere (0:ℂ) (r j)) := by
    ext z
    simp [Set.mem_pi,torus,r]
  rw [he]
  exact isCompact_univ_pi fun j => isCompact_sphere _ _

variable [Fintype D] [Fintype X]

def Bounds (t : ℝ) (v : InfinitePlace K) (p : Present K (D × X) ν) : Prop :=
  ∃ b : D → (Option ν → ℂ) → ℝ, (∀ d, ContinuousOn (b d) (torus t p)) ∧
    ∀ z ∈ torus t p, (∀ d, (∑ x, ‖MvPolynomial.eval₂ v.embedding z (p.S (d,x))‖ ^ 2)
      ≤ Real.exp (2*b d z)) ∧
      Real.log (Fintype.card D) / 2 + (∑ d, (Fintype.card D:ℝ)⁻¹ * b d z) ≤ p.M

theorem bounded {v : InfinitePlace K} {p : Present K (D × X) ν} (hu : Bounds t v p) :
    ∃ E : ℝ, ∀ {I : Type} [Fintype I] {Z : I → Type} [∀ i, Fintype (Z i)]
      (g : D → ∀ i, Z i) (B : I → Finset Plane),
      UniformFibers read t v (bodyState g B p) E := by
  obtain ⟨b,hc,hb⟩ := hu
  have hct : ContinuousOn (fun z => ∑ d, |b d z|) (torus t p) :=
    continuousOn_finsetSum _ fun d _ => (hc d).abs
  obtain ⟨E,hE⟩ := ((compact_torus t p).image_of_continuousOn hct).bddAbove
  refine ⟨E,?_⟩
  intro I _ Z _ g B z hz
  obtain ⟨hn,hm⟩ := hb z hz
  refine ⟨fun d => b d z,?_,hm,hE (Set.mem_image_of_mem _ hz)⟩
  intro d
  refine le_trans (le_of_eq ?_) (hn d)
  exact fiber_sum (fun y => ‖MvPolynomial.eval₂ v.embedding z y‖ ^ 2) (by simp)
    g B (fun d x => p.S (d,x)) d

end
end Erdos366.Rear
