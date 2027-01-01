import SK172ContactKernel
namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.RealLocal Global366.Jet.L63
open Erdos366.Layer Erdos366.Transport Erdos366.Cells MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 7200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

variable {p : Nat.Primes} {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Reindex the actual unordered contacts by the occupied entries
of the finite shift grid. An unoccupied entry contributes zero. -/
theorem contactGrid (v : PPlace E p.val) (Q : Fin N → Gal(E/ℚ) → Prop)
    (τ : ι → Erdos366.Layer.Slot p E) (e : ι → Fin N × Gal(E/ℚ))
    (hin : Function.Injective e)
    (he : ∀ z, τ z = (((e z).1.val:ℤ), atBranch v (e z).2))
    (hm : ∀ i g, Q i g ↔ ∃ z, e z = (i,g)) :
    pairs τ (fun _ => 1) = Real.log p.val * fullTotal v (fun i g => if Q i g then 1 else 0) := by
  let f (x y : Fin N × Gal(E/ℚ)) :=
    Real.log p.val * (1 / (p.val:ℝ)^x.1.val *
      (fullKernel v x.1 y.1 x.2 y.2 * (if Q y.1 y.2 then 1 else 0) *
        (if Q x.1 x.2 then 1 else 0)))
  have hout (x : Fin N × Gal(E/ℚ)) (hx : x ∉ Set.range e) : ¬ Q x.1 x.2 :=
    fun h => hx ((hm _ _).mp h)
  have hyes (x : ι) : Q (e x).1 (e x).2 := (hm _ _).mpr ⟨x,rfl⟩
  have hpair (x y : ι) : edge τ x y = f (e x) (e y) := by
    simp only [edge,f,he,ite_eq_left (hyes _),mul_one]
    by_cases h : y = x
    · subst y
      simp [fullKernel,fullRaw]
    · rw [ite_eq_right h,contactNat]
  have hs : (∑ x, ∑ y, edge τ x y) = ∑ x, ∑ y, f x y := by
    refine Fintype.sum_of_injective e hin _ _ ?_ ?_
    · intro x hx
      simp [f,hout x hx]
    intro x
    refine Fintype.sum_of_injective e hin _ _ ?_ (hpair x)
    intro y hy
    simp [f,hout y hy]
  simp only [pairs,dots,Nat.cast_one,one_mul,hs, Fintype.sum_prod_type,fullTotal,
    ← mul_div_assoc]
  congr 1
  simp only [Finset.mul_sum,f]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.contactGrid
