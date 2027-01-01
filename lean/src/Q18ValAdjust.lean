import Q18ValIntegral

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}
variable [IsGalois ℚ E] [Fintype ι] [DecidableEq ι] (τ : ι → Layer.Slot p E)
    (q : ι → ℕ) (F : Coordinates p E m) (u : Fin m → Tilt p)
    {b c : ι → Fin m → E} (B : Clearing p b) (C : Clearing p c)
    (i : ι) (d : ι → E)

theorem adjusted_integral (hu : ∀ j, u j ≠ 0)
    (hb : Independent τ b) (hc : Independent τ c)
    (hd : d i ≠ 0) (hq : ∀ j, q j < q i → d j = 0) (ht : ∀ j, τ j ≠ τ i → d j = 0)
    (he : ∀ j, j ≠ i → c j = b j) (hi : c i = ∑ j, d j • b j)
    (hs : ∀ j, j ≠ i → C.scale j = B.scale j)
    (z : ι → 𝓞 E) (hz : ∀ j, C.scale i * d j = (z j : E) * B.scale j) :
    adjusted τ q F u C = adjusted τ q F u B + charge τ q i (d i) := by
  have hne : (z i : E) ≠ 0 := by
    have h := mul_ne_zero (C.ne i) hd
    rw [hz i] at h
    exact left_ne_zero_of_mul h
  have hrel := congrArg (charge τ q i) (hz i)
  rw [charge_mul τ q i (C.ne i) hd,charge_mul τ q i hne (B.ne i)] at hrel
  have hsum : ∑ j ∈ Finset.univ.erase i, charge τ q j (C.scale j) =
      ∑ j ∈ Finset.univ.erase i, charge τ q j (B.scale j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hs j (Finset.mem_erase.mp hj).1]
  unfold adjusted
  rw [integral_move τ q F u B C i d hu hb hc hd hq ht he hi hs z hz,
    ← Finset.sum_erase_add _ (fun j => charge τ q j (C.scale j)) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => charge τ q j (B.scale j)) (Finset.mem_univ i),hsum]
  linarith only [hrel]

end
end Erdos366.Flag
