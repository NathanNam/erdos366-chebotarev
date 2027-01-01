import SK185Solve
import SK185Last
import SK185SafeDiv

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

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Finset
/-- Choose distinct pivots first, then solve their homogeneous
constraints with controlled coefficients. Normalize exactly once. -/
theorem sweep185 {X : ℝ} (hx : 2 ≤ X) (hN : (N:ℝ) ≤ X) (k : ℕ)
    (r : Matrix (Fin N) A E) (hr : ∀ i j, box185 (X^k) (r i j))
    (hi : LinearIndependent E (fun j a => r j a))
    {p : ℕ} (hs : ∀ z : E, box185 (X^(2*degree185 k (Fintype.card (A ⊕ Fin N))+1)) z → safe p z)
    (gain : Fin N → ℝ) (ord : A ≃ Fin (Fintype.card A)) :
    sweepUse p r gain ord := by
  let I := {i // 0 < gain i}
  let l := degree185 k (Fintype.card (A ⊕ Fin N))
  obtain ⟨last,hli,hl⟩ := last185 r gain ord hi
  have hb (i : I) : ∃ c : Fin N → E, (∀ j, safe p (c j) ∧ (gain j < gain i.val → c j = 0)) ∧
      (∑ j, c j * r j (last i)) = 1 ∧
      ∀ a, safe p (∑ j, c j * r j a) ∧ (ord (last i) < ord a → (∑ j, c j * r j a) = 0) := by
    obtain ⟨u,hu,hn,hz⟩ := hl i
    obtain ⟨y,hy,ha,hb,hne⟩ := solve185 hx hN k (fun a j => r j a) (fun a j => hr j a)
      (fun a => ord (last i) < ord a) (fun j => gain j < gain i.val)
      (fun j => r j (last i)) u hz hu hn
    let t := fun a => ∑ j, y j * r j a
    have ht (a : A) : safe p (t a) :=
      hs _ (kernelDot185 hx hN l hy fun j => grow185 hx (degreeBase185 _ _) (hr j a))
    let c := fun j => y j / t (last i)
    have he (a : A) : (∑ j, c j * r j a) = t a / t (last i) := by
      unfold c
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div]
    refine ⟨c,fun j => ⟨?_,?_⟩,?_,fun a => ?_⟩
    · exact safeDiv185 (hs _ (grow185 hx (show l ≤ 2*l+1 by omega) (hy j))) (ht _)
    · intro h
      simp [c,hb j h]
    · rw [he,div_self (show t (last i) ≠ 0 from hne)]
    · rw [he]
      exact ⟨safeDiv185 (ht a) (ht _),fun h => by rw [show t a = 0 from ha a h,zero_div]⟩
  choose c hc using hb
  exact ⟨last,c,hli,hc⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sweep185
