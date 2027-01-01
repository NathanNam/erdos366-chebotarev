import SK172Bands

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
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

open Erdos366.Scalar
open OAI.NumberTheory.Beal.Jets.Build
variable {β : Type} [Fintype β]
  (B : β → Band) (σ : β → Gal(E/ℚ))
  (h : Pieces (v := v.val) (reportBands v.val.resPrime B) σ)

/-- Capacity of the order-one family on a quotient large enough for
every physical window, in the given sector of the scaled model. -/
theorem nominalFine :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : ℝ} (W : ScaledModel v.val κ) (I : Sector), 0 < κ →
    ∀ H : ℝ, C < H → ∃ k r : ℕ, 1 ≤ k ∧ k < r ∧
      (∀ j : β, (B j).hi * H ≤ Erdos366.Rho.top v.val.resPrime k k r) ∧
      (jet W I (reportBands v.val.resPrime B) (Erdos366.SplitDigits.incl v.val) σ
        (fun _ => 1) k r 0 (Finset.univ : Finset β).toList H).cap (up 0) =
        Asymptotic.const W.U (I.mass * (H * (∑ j, logSize (B j)) -
          contacts (v := v.val) (reportBands v.val.resPrime B)
            (Erdos366.SplitDigits.incl v.val) σ (fun _ => 1) h)) := by
  let q := v.val.resPrime
  let A := reportBands q B
  let e := Erdos366.SplitDigits.incl v.val
  obtain ⟨C,hC,hs⟩ := self_overlap (v := v.val) A e σ (fun _ => 1) h
  refine ⟨C,hC,?_⟩
  intro κ W I hκ H hH
  have hq : 1 < (q.val:ℝ) := by exact_mod_cast q.property.one_lt
  have hp := Real.log_pos hq
  obtain ⟨k₀,hk₀,hk⟩ := hs W I hκ H hH
  let Y := ∑ j, (B j).hi * H
  obtain ⟨n,hn⟩ := exists_nat_gt (Y / Real.log q.val)
  let k := max k₀ n
  have hk' : 1 ≤ k := hk₀.trans_le (le_max_left _ _)
  obtain ⟨r₀,hr₀,hr⟩ := hk k (le_max_left _ _)
  obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt (k:ℝ) hq
  let r := max r₀ (k+w)
  have hkw : w ≤ r - k := Nat.le_sub_of_add_le' (le_max_right _ _)
  refine ⟨k,r,hk',hr₀.trans_le (le_max_left _ _),?_,?_⟩
  · intro j
    have ht : (k:ℝ) ≤ (q.val:ℝ)^(r-k) := hw.le.trans (pow_le_pow_right₀ hq.le hkw)
    rw [Erdos366.Rho.top,min_eq_left ht]
    have hsum : (B j).hi * H ≤ Y := Finset.single_le_sum
      (f := fun i => (B i).hi * H)
      (fun i _ => mul_nonneg (B i).hi_pos.le (hC.trans hH).le) (Finset.mem_univ j)
    exact hsum.trans (((div_lt_iff₀ hp).mp hn).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_right k₀ n)) hp.le))
  · have hw' : C * (1 + valP v.val.resPrime 1) < H := by simpa [valP_one] using hH
    have hh := (hr r (le_max_left _ _) 1 hw' (q.val^k) (dvd_refl _) (one_dvd _) 0
      (Finset.univ : Finset β).toList (fun j => Finset.mem_toList.mpr (Finset.mem_univ j))).1
    rw [onMod_cap, BProbe.scale_apply, show frequencyMass A (fun _ => 1) = ∑ j, logSize (B j) from reportedMass q B] at hh
    exact hh

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.nominalFine
