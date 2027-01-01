import SK231Rms
import SK231Band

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



open WindowPrice
open scoped BigOperators
variable (p : Plan d G)

omit [IsGalois ℚ E] in
theorem one231 {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (l : L) (J : Band) (f : X → 𝓞 E) (hf : A.Typed (p.tag l) f) (g : Gal(E/ℚ))
    {B P : ℝ} (hB : 0 ≤ B) (hP : 0 ≤ P)
    (h : ∀ x (σ : E →ₐ[ℚ] ℂ), ‖σ (f x : E)‖ ≤ Real.exp B)
    (ho : p.κ₀ * Real.exp G < share d l * J.lo)
    (hm : (p.tag l).mass ≤ 2*p.out.mass)
    (hp : let I := expanded d l J 1 one_pos G; WindowPrice.psi (I.lo / I.hi) ≤ P)
    (T : ℝ) :
    let m := RingOfIntegers.mapRingHom g.toRingHom
    p.κ₀ * (Test.win (Win.marker (A := A) (K := E) (p.tag l)
      (fun w => m (f w)) (fun _ _ he => congrArg m (hf he)))
      (expanded d l J 1 one_pos G) T).fee ≤
      (2*p.out.mass) * (Real.exp 1 / Real.exp G) * (P + (B+1)) := by
  intro m
  let I := expanded d l J 1 one_pos G
  let W := Win.marker (A := A) (K := E) (p.tag l) (fun w => m (f w))
    (fun _ _ he => congrArg m (hf he))
  have hκ := p.pos
  have hm' := (p.tag l).mass_pos
  have hw := I.width_pos
  rw [Test.win,Test.fee_run,Cmd.fee]
  change p.κ₀ * ((p.tag l).mass * I.width * (WindowPrice.psi (I.lo/I.hi) + W.rms)) ≤ _
  have ha : WindowPrice.psi (I.lo/I.hi) + W.rms ≤ P + (B+1) :=
    add_le_add hp (rms231 (p.tag l) f hf g hB h)
  rw [← mul_assoc,← mul_assoc,mul_comm p.κ₀,mul_assoc _ p.κ₀]
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul hm (width231 d p l J ho)
    (by positivity) (mul_nonneg (by norm_num) p.out.mass_pos.le)) (by positivity)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.one231
