import DB12Final
import DB12Stock
import DB12Index

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases
open Erdos366.UniformStep (width Fits)
variable {β E : Type} [Field E] [NumberField E] {H : ℕ}
variable {σ : Type} [Fintype σ] {C : ℝ} {k e : ℕ}
  {P : Pair β E → σ → List (Entry β E)} {D : Pair β E → ℕ → ℝ}
  {n : σ → ℕ} {T : σ → ℝ} {a : Pair β E × Piece → Fin H}

/-- One level. The first m+1 candidate indices share the same fillers,
and the number of available slots is fixed before choosing periods.
This enumeration need not respect the later installation order. -/
theorem placement (m : ℕ) (J : List (Pair β E)) (nd : J.Nodup) (all : ∀ i, i ∈ J)
    (hc : 0 ≤ C) (ok : ∀ i s, Pattern left width C (P i s))
    (labels : ∀ i s, ∀ r ∈ P i s, (r.leaf,r.aut) = i)
    (he : 0 < e) (hi : ∀ i, C+1 < D i 0) (inc : ∀ i, ∀ r < k, 1 ≤ step (D i) e r)
    (hn : ∀ s, n s ≤ k) (ht : ∀ s, 0 < T s)
    (balance : ∀ i s, D i (n s) + total width (P i s) = T s)
    :
    let N := m+1+budget J P e k
    ∃ (a : Pair β E × Piece → Fin N) (x : Fin N → σ → ℝ),
      Set.InjOn a (active P D e k) ∧ (∀ b ∈ active P D e k, m < (a b).val) ∧
      (∀ j s, 0 ≤ x j s ∧ x j s < T s) ∧
      ∀ j : Fin N, j.val ≤ m → (∀ s, x j s = 0) ∧
        ∀ s (h : Pair β E → ℝ) (hh : ∀ i, 0 ≤ h i),
          Tiles (fun r => x r s) (T s) (J.flatMap (block P D e n a j s h hh)) := by
  obtain ⟨a,inj,after⟩ := index_slots (inventory J P D e k) m (mem_inventory all)
    (inventory_length J P D he k)
  obtain ⟨x,bounds,use⟩ := tiles hc ok labels he hi inc hn ht balance inj
  refine ⟨a,x,inj,after,bounds,?_⟩
  intro j hj
  have free : ∀ b ∈ active P D e k, a b ≠ j := by
    intro b hb eq
    have h := after b hb
    rw [eq] at h
    exact (not_lt_of_ge hj) h
  have good := use j free
  exact ⟨good.1,fun s => good.2 s J nd all⟩

end
end Erdos366.CommonCuts
