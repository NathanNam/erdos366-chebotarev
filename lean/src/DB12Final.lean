import DB12Active
import DB12Assembly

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

/-- Construct the schedule input for every symbol. A single phase array
works simultaneously for every candidate outside the filler slots,
and is independent of the order of the pairs. -/
theorem tiles (hc : 0 ≤ C) (ok : ∀ i s, Pattern left width C (P i s))
    (labels : ∀ i s, ∀ r ∈ P i s, (r.leaf,r.aut) = i)
    (he : 0 < e) (hi : ∀ i, C+1 < D i 0) (inc : ∀ i, ∀ r < k, 1 ≤ step (D i) e r)
    (hn : ∀ s, n s ≤ k) (ht : ∀ s, 0 < T s)
    (balance : ∀ i s, D i (n s) + total width (P i s) = T s)
    (inj : Set.InjOn a (active P D e k)) :
    ∃ x : Fin H → σ → ℝ, (∀ j s, 0 ≤ x j s ∧ x j s < T s) ∧
      ∀ j, (∀ b ∈ active P D e k, a b ≠ j) →
        (∀ s, x j s = 0) ∧
        ∀ s (J : List (Pair β E)), J.Nodup → (∀ i, i ∈ J) →
        ∀ (h : Pair β E → ℝ) (hh : ∀ i, 0 ≤ h i),
          Tiles (fun r => x r s) (T s) (J.flatMap (block P D e n a j s h hh)) := by
  have pair : ∀ i s,
      let U := pool left width (P i) (D i) e (n s)
      let d := dest left width 0 (P i s)
      FitsOrder left width d (P i s) U 0 (T s) ∧
      (∀ b ∈ U, 0 < span b) ∧ ∀ b ∈ U, 0 ≤ d b.1 ∧ d b.1 < T s := by
    intro i s
    obtain ⟨δ,p,m⟩ := full_pool hc (ok i)
    obtain ⟨_,_,_,_,lower,q⟩ := m (D i) e k he (hi i) (inc i) (n s) (hn s)
    obtain ⟨fit,bounds⟩ := q s
    rw [balance i s] at fit bounds
    have pos := fun b hb => p.trans_le (lower b hb).1
    refine ⟨fit,pos,?_⟩
    intro b hb
    obtain ⟨l,u⟩ := bounds b hb
    exact ⟨l,lt_of_lt_of_le (lt_add_of_pos_right _ (pos b hb)) u⟩
  let d := fun (s : σ) (b : Pair β E × Piece) => dest left width 0 (P b.1 s) b.2.1
  have plan := fun s => assign (ht s) (active P D e (n s)) a (d s)
    (inj.mono (active_mono (hn s))) (fun b hb => (pair b.1 s).2.2 b.2 hb)
  choose x hx using plan
  refine ⟨fun j s => x s j,fun j s => (hx s).1 j,?_⟩
  intro j outside
  have zer := fun s => (hx s).2.2 j (fun b hb => outside b (active_mono (hn s) hb))
  refine ⟨zer,?_⟩
  intro s J nd all h hh
  apply assemble nd all (fun i => raw_pair (labels i s))
  intro i
  exact raw_join j (fun b => a (i,b)) i (hh i) (pair i s).1 (pair i s).2.1 (zer s)
    (fun b hb => (hx s).2.1 (i,b) hb)

end
end Erdos366.CommonCuts
