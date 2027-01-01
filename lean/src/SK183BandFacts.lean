import SK140Rows

namespace Erdos366.Skeleton.ShortRows
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Global366 Global366.SlotEnergy Global366.GainLink Global366.GainLink.Packet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400

variable (D : Mesh)

theorem bandPos183 {m : ℕ} (hm : m ≤ D.N) : 0 < D.z m :=
  D.positive.trans_le (D.increasing.monotoneOn (Nat.zero_le _) hm (Nat.zero_le _))

theorem bandMid183 {m : ℕ} (hm : m < D.N) :
    (D.z m + D.z (m+1)) / 2 ∈ Set.Ioo (D.z m) (D.z (m+1)) := by
  have h : D.z m < D.z (m+1) := D.increasing hm.le hm (Nat.lt_succ_self m)
  exact ⟨by linarith only [h],by linarith only [h]⟩

/-- Closed endpoints are allowed, as in the actual local row test. -/
theorem resonantIcc183 (s ρ : ℝ) (p : Nat.Primes) {m : ℕ} (hm : m < D.N) :
    resonant D s ρ p m ↔
      (p.val : ℝ) ∈ Set.Icc (ρ*s / D.z (m+1)) (s / D.z m) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [resonant,and_iff_right hm,Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp,
    div_le_iff₀ (bandPos183 D hm),le_div_iff₀ (bandPos183 D hm.le),
    mul_comm (D.z m),mul_comm (D.z (m+1))]
  exact and_comm

/-- Even if the consecutive pieces share an endpoint, a band of
strictly positive length cannot be contained in both. -/
theorem resonantUnique183 {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ)
    {p : Nat.Primes} {m k : ℕ} (hm : resonant D s ρ p m) (hk : resonant D s ρ p k) :
    m = k := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have h : s / p.val < ρ*s / p.val := div_lt_div_of_pos_right (lt_mul_of_one_lt_left hs hρ) hp
  have aux (i j : ℕ) (hi : resonant D s ρ p i) (hj : resonant D s ρ p j) : j ≤ i := by
    by_contra! hij
    exact h.not_ge ((hi.2.2.trans
      (D.increasing.monotoneOn hi.1 hj.1.le hij)).trans hj.2.1)
  exact le_antisymm (aux k m hk hm) (aux m k hm hk)

/-- A uniform bound on all resonant rational primes. -/
theorem resonantOuter183 {s ρ : ℝ} {p : Nat.Primes} {m : ℕ}
    (hm : resonant D s ρ p m) :
    (p.val : ℝ) ∈ Set.Icc (ρ*s / D.z D.N) (s / D.z 0) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have h := hm.2.2.trans (D.increasing.monotoneOn hm.1 (le_refl D.N) hm.1)
  have k := (D.increasing.monotoneOn (Nat.zero_le _) hm.1.le (Nat.zero_le _)).trans hm.2.1
  rw [Set.mem_Icc,div_le_iff₀ (bandPos183 D le_rfl),le_div_iff₀ D.positive,
    mul_comm (p.val:ℝ),mul_comm (p.val:ℝ)]
  exact ⟨(div_le_iff₀ hp).mp h,(le_div_iff₀ hp).mp k⟩

theorem finiteResonant183 (s ρ : ℝ) :
    {p : Nat.Primes | ∃ m, resonant D s ρ p m}.Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt (s / D.z 0)
  refine ((Set.finite_Iio n).preimage
    (show Set.InjOn (fun p : Nat.Primes => p.val) _ from Subtype.val_injective.injOn)).subset ?_
  rintro p ⟨m,hm⟩
  exact Nat.cast_lt.mp ((resonantOuter183 D hm).2.trans_lt hn)

end
end Erdos366.Skeleton.ShortRows
#print axioms Erdos366.Skeleton.ShortRows.bandPos183
#print axioms Erdos366.Skeleton.ShortRows.bandMid183
#print axioms Erdos366.Skeleton.ShortRows.resonantIcc183
#print axioms Erdos366.Skeleton.ShortRows.resonantUnique183
#print axioms Erdos366.Skeleton.ShortRows.resonantOuter183
#print axioms Erdos366.Skeleton.ShortRows.finiteResonant183
