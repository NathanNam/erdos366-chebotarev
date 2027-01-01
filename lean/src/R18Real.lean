import R18Boundary
import R18Volume

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι κ : Type} {m n : ℕ}
variable [IsGalois ℚ E] (τ : ι → Layer.Slot p E) (σ : κ → Layer.Slot p E)
    (q : ι → ℕ) (r : κ → ℕ)
    (F : Coordinates p E m) (G : Coordinates p E n)
variable {a : ι → Fin m → E} {c : κ → Fin m → E} {b : κ → Fin n → E}
    (C : Clearing p (triangle a c b))
variable [Fintype ι] [Fintype κ]

theorem order_add : orderSum (Sum.elim q r) = orderSum q + orderSum r := by
  unfold orderSum
  rw [Fintype.sum_sum_type]
  rfl

theorem energy_join (u : Fin m → Tap p) (v : Fin n → Tap p) :
    Fin.append (fun i => energy p (u i)) (fun j => energy p (v j)) =
    fun k => nu p (Fin.append (fun i => (u i).val) (fun j => (v j).val) k) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]; rfl
  · simp only [Fin.append_right]; rfl

/-- The two-block separation rule, for arbitrary field entries and
signed real shifts. The weak gap condition suffices, with the cost of the
second diagonal computed after clearing the original rows. -/
theorem add_signed (ha : Independent τ a) (hb : Independent σ b)
    (d : Fin m → ℝ) (e : Fin n → ℝ)
    (hgap : ∀ i j, threshold σ r G C + e j ≤ d i) :
    signedCost (Sum.elim τ σ) (Sum.elim q r) (diagonal F G) (triangle a c b) (Fin.append d e) =
      signedCost τ q F a d + signedCost σ r G b e := by
  obtain ⟨eA,hA,_,_,tA⟩ := signed_laws τ q F a ha
  obtain ⟨eB,hB,_,_,tB⟩ := signed_laws σ r G b hb
  obtain ⟨eC,hC,_,_,tC⟩ := signed_laws (Sum.elim τ σ) (Sum.elim q r) (diagonal F G)
    (triangle a c b) (independent τ σ a c b ha hb)
  rw [order_add] at tC
  refine boundary (p := p) _ _ _ _ _ _ hA hB hC tA tB tC ?_ d e hgap
  intro u v h0 hg
  let x := fun i => (u i).val
  let y := fun j => (v j).val
  have hx : ∀ i, x i ≠ 0 := fun i => (u i).property
  have hy : ∀ j, y j ≠ 0 := fun j => (v j).property
  have hw := each (P := fun z => z ≠ 0) x y hx hy
  rw [energy_join, eC _ hw]
  exact (add_volume τ σ q r F G C ha hb x y hx hy h0 hg).trans
    (congrArg₂ (· + ·) (eA x hx).symm (eB y hy).symm)

end
end Erdos366.Split
