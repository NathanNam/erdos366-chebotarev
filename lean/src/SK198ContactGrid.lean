import SK172Contact
import SK182Residual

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open OAI.NumberTheory.Beal.Jets Global366.RealLocal Global366.Jet.L63
open Erdos366.Layer Erdos366.Transport Erdos366.Cells MeasureTheory

variable {p : Nat.Primes} {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A contact between two slots occurs with the product of both orders.
Only nonzero entries of the target grid need preimages. -/
theorem contactGrid198 (v : PPlace E p.val) (Q : Fin N → Gal(E/ℚ) → ℕ)
    (τ : ι → Erdos366.Layer.Slot p E) (r : ι → ℕ) (e : ι → Fin N × Gal(E/ℚ))
    (hin : Function.Injective e)
    (he : ∀ z, τ z = (((e z).1.val:ℤ), atBranch v (e z).2))
    (hr : ∀ z, Q (e z).1 (e z).2 = r z)
    (hm : ∀ i g, 0 < Q i g → ∃ z, e z = (i,g)) :
    pairs τ r = Real.log p.val * fullTotal v (fun i g => Q i g) := by
  let f (x y : Fin N × Gal(E/ℚ)) :=
    Real.log p.val * (1 / (p.val:ℝ)^x.1.val *
      (fullKernel v x.1 y.1 x.2 y.2 * Q y.1 y.2 * Q x.1 x.2))
  have hout (x : Fin N × Gal(E/ℚ)) (hx : x ∉ Set.range e) : Q x.1 x.2 = 0 :=
    Nat.eq_zero_of_not_pos fun h => hx (hm _ _ h)
  have hpair (x y : ι) : (r x:ℝ) * (r y * edge τ x y) = f (e x) (e y) := by
    simp only [edge,f,he,hr]
    by_cases h : y = x
    · subst y
      simp [fullKernel,fullRaw]
    · rw [ite_eq_right h,contactNat]
      ring
  have hs : (∑ x, ∑ y, (r x:ℝ) * (r y * edge τ x y)) = ∑ x, ∑ y, f x y := by
    refine Fintype.sum_of_injective e hin _ _ ?_ ?_
    · intro x hx
      simp [f,hout x hx]
    intro x
    refine Fintype.sum_of_injective e hin _ _ ?_ (hpair x)
    intro y hy
    simp [f,hout y hy]
  unfold pairs dots
  simp only [Finset.mul_sum,hs,Fintype.sum_prod_type,fullTotal,← mul_div_assoc]
  congr 1
  simp only [f]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.contactGrid198
