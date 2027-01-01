import PulseMeshAt

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Reflection
variable {M : ℕ}

theorem avg_flat (hM : M.Prime) (c : ℝ) : avg M (fun _ => c) = c := by
  have hm : 1 < (M:ℝ) := by exact_mod_cast hM.one_lt
  rw [avg,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hM.pos,Nat.cast_one,
    mul_div_cancel_left₀ _ (sub_pos.mpr hm).ne']

theorem avg_perm_power (hM : M.Prime) (p : Nat.Primes) (hp : p.val ≠ M) (r : ℕ)
    (x : ℕ → ℝ) : avg M (fun a => x (p.val^r * a % M)) = avg M x := by
  let f := fun a => p.val^r * a % M
  have hc : M.Coprime (p.val^r) := ((Nat.coprime_primes hM p.prop).mpr (Ne.symm hp)).pow_right r
  have inj : Set.InjOn f ↑(Ico 1 M) := by
    intro a ha b hb he
    exact (Nat.ModEq.cancel_left_of_coprime (a:=a) (b:=b) (c:=p.val^r) hc he).eq_of_lt_of_lt
      (mem_Ico.mp ha).2 (mem_Ico.mp hb).2
  have sub : (Ico 1 M).image f ⊆ Ico 1 M := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    refine mem_Ico.mpr ⟨Nat.pos_of_ne_zero ?_,Nat.mod_lt _ hM.pos⟩
    intro he
    rcases hM.dvd_mul.mp (Nat.dvd_of_mod_eq_zero (show p.val^r * b % M = 0 from he)) with h|h
    · exact hM.coprime_iff_not_dvd.mp hc h
    · exact Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hb).1 (mem_Ico.mp hb).2 h
  have eq := eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  have hs := Finset.sum_image (f := x) inj
  rw [eq] at hs
  exact congrArg (fun t => t / ((M:ℝ)-1)) hs.symm

theorem unit_kernel (hM : M.Prime) (p : Nat.Primes) (r : ℕ)
    (x : ℝ → ℕ → ℝ) (w : ℝ) (hw : 1 ≤ w) :
    kernel M p 0 x (tableSample (tableBit unitBand)) r w =
      if 0 < r ∧ w < 2 then avg M (x ((p.val:ℝ)^r*w)) else 0 := by
  have ht (u : ℝ) : tableSample (tableBit unitBand) u =
      fun _ => if 1 ≤ u ∧ u < 2 then (1:ℝ) else 0 := by
    funext a
    simp [tableSample,tableBit,unitBand]
  by_cases hr : r = 0
  · by_cases hp : p.val = M <;> by_cases hw' : w < 2 <;>
      simp [kernel,hr,ht,hp,hw,hw',avg_flat hM]
  have hp : 2 ≤ (p.val:ℝ)^r*w := by
    have hp2 : 2 ≤ (p.val:ℝ) := by exact_mod_cast p.prop.two_le
    exact hp2.trans ((le_self_pow₀ (Read366.pgt p).le hr).trans
      (le_mul_of_one_le_right (by positivity) hw))
  by_cases he : p.val = M
  · rw [he] at hp
    by_cases hw' : w < 2 <;>
      simp [kernel,hr,along,he,ht,not_lt.mpr hp,hw,hw',avg_flat hM,Nat.pos_of_ne_zero hr]
  by_cases hw' : w < 2 <;>
    simp [kernel,hr,along,he,ht,not_lt.mpr hp,hw,hw',avg_flat hM,Nat.pos_of_ne_zero hr,
      avg_perm_power hM p he]

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
#print axioms avg_flat
#print axioms avg_perm_power
#print axioms unit_kernel
