import BU78Paths
import SK141Model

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


open Erdos366.QuotientTerm Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.SameGate (Separate level)
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Transcendence.Tensor Erdos366.CascadeGate Erdos366.BaseChange
set_option maxHeartbeats 3400000
set_option maxRecDepth 13000

variable {β : Type}

theorem clear1526 (I : Finset β) (n : β → ℕ) (D : ℕ) (le : ∀ i ∈ I, n i ≤ D)
    (h : ∑ i ∈ I, ((2:ℝ)^n i)⁻¹ = 1) :
    ∑ i ∈ I, (2:ℕ)^(D-n i) = 2^D := by
  suffices eq : (∑ i ∈ I, (2:ℝ)^(D-n i)) = (2:ℝ)^D by exact_mod_cast eq
  calc
    _ = ∑ i ∈ I, (2:ℝ)^D * ((2:ℝ)^n i)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_sub₀ _ (by norm_num) (le i hi)]
    _ = _ := by rw [← Finset.mul_sum,h,mul_one]

theorem deepest1526 (I : Finset β) (n : β → ℕ) (many : 1 < I.card)
    (h : ∑ i ∈ I, ((2:ℝ)^n i)⁻¹ = 1) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < n i ∧ n j = n i ∧ ∀ l ∈ I, n l ≤ n i := by
  obtain ⟨i,hi,le⟩ := Finset.exists_max_image I n
    (Finset.card_pos.mp (Nat.zero_lt_of_lt many))
  have eq := clear1526 I n (n i) le h
  have hp : 0 < n i := by
    by_contra! hz
    have e : n i = 0 := by omega
    simp [e] at eq
    omega
  have dvd : 2 ∣ (2:ℕ)^n i := dvd_pow_self _ hp.ne'
  by_cases ex : ∃ j ∈ I.erase i, n j = n i
  · obtain ⟨j,hj,hj'⟩ := ex
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    exact ⟨i,hi,j,mem,ne.symm,hp,hj',le⟩
  · have even : 2 ∣ ∑ j ∈ I.erase i, (2:ℕ)^(n i - n j) := by
      apply Finset.dvd_sum
      intro j hj
      have lt : n j < n i := lt_of_le_of_ne (le j (Finset.mem_erase.mp hj).2)
        (fun he => ex ⟨j,hj,he⟩)
      exact dvd_pow_self _ (Nat.sub_ne_zero_of_lt lt)
    rw [← Finset.add_sum_erase _ _ hi,Nat.sub_self,pow_zero] at eq
    omega

theorem reduce1526 (I : Finset β) (n : β → ℕ) (i j : β) (hi : i ∈ I) (hj : j ∈ I)
    (ne : i ≠ j) (pos : 0 < n i) (eq : n j = n i)
    (h : ∑ l ∈ I, ((2:ℝ)^n l)⁻¹ = 1) :
    ∑ l ∈ I.erase j, ((2:ℝ)^(if l = i then n i - 1 else n l))⁻¹ = 1 := by
  have mem : i ∈ I.erase j := Finset.mem_erase.mpr ⟨ne,hi⟩
  rw [← Finset.add_sum_erase _ _ hj,← Finset.add_sum_erase _ _ mem,eq] at h
  rw [← Finset.add_sum_erase _ _ mem,ite_eq_left rfl]
  have e : ((2:ℝ)^(n i-1))⁻¹ = ((2:ℝ)^n i)⁻¹ + ((2:ℝ)^n i)⁻¹ := by
    have hh : (2:ℝ)^n i = (2:ℝ)^(n i-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel pos]
    rw [hh,mul_inv_rev]
    ring
  rw [e,add_assoc]
  refine Eq.trans ?_ h
  congr 2
  apply Finset.sum_congr rfl
  intro l hl
  rw [ite_eq_right (Finset.mem_erase.mp hl).1]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clear1526
#print axioms Erdos366.Skeleton.Neutral.deepest1526
#print axioms Erdos366.Skeleton.Neutral.reduce1526
