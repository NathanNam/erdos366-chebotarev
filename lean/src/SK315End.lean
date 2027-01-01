import SK315Mass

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


open Erdos366.Skeleton.ShortRows

theorem ioc315 (q r : ℕ) (T : Finset Nat.Primes) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hT : ∀ p ∈ T, (p.val:ℝ) ∈ Set.Ioc a b ∧ p.val ≡ r [MOD q]) :
    (∑ p ∈ T, Real.log p.val) ≤ theta315 q r b - theta315 q r a := by
  let A := (Finset.Icc 0 ⌊a⌋₊).filter (fun p => p.Prime ∧ p ≡ r [MOD q])
  let B := (Finset.Icc 0 ⌊b⌋₊).filter (fun p => p.Prime ∧ p ≡ r [MOD q])
  have hs : A ⊆ B := by
    intro p hp
    obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (Finset.mem_Icc.mp h).2.trans (Nat.floor_mono hab)⟩,hp⟩
  let f : Nat.Primes → ℕ := fun p => p.val
  have he : (∑ p ∈ T, Real.log p.val) = ∑ p ∈ T.image f, Real.log ((p : ℕ) : ℝ) := by
    rw [Finset.sum_image (show Set.InjOn f T from fun _ _ _ _ h => Subtype.ext h)]
  change _ ≤ (∑ p ∈ B, Real.log (p:ℝ)) - ∑ p ∈ A, Real.log (p:ℝ)
  rw [he,← Finset.sum_sdiff_eq_sub hs]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
    have hv := hT w hw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (Nat.le_floor_iff (ha.trans hab)).mpr hv.1.2⟩,w.property,hv.2⟩,?_⟩
    intro hh
    exact hv.1.1.not_ge ((Nat.le_floor_iff ha).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2)
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1.one_le)

def band315 (D : Mesh) (s ρ : ℝ) (q r m : ℕ) : Finset Nat.Primes :=
  (cellPrimes183 D s ρ m).filter (fun p => p.val ≡ r [MOD q])

theorem envelope315 (D : Mesh) (q r : ℕ) (w : ℕ → ℕ) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ) :
    (∑ m ∈ Finset.range D.N, (w m : ℝ) *
      ∑ p ∈ band315 D s ρ q r m, Real.log p.val) / s ≤
    ∑ m ∈ Finset.range D.N, (w m : ℝ) *
      (theta315 q r ((1/D.z m)*s) / s - theta315 q r ((1/D.z (m+1))*s) / s) := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun m hm => ?_
  have hn := Finset.mem_range.mp hm
  have ha := bandPos183 D hn.le
  have hb := bandPos183 D hn
  rw [mul_div_assoc,← sub_div]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ hs.le
  refine ioc315 _ _ _ (mul_pos (div_pos one_pos hb) hs).le ?_ ?_
  · have hle : D.z m ≤ D.z (m+1) := D.increasing.monotoneOn hn.le hn (Nat.le_succ m)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left one_pos.le ha hle) hs.le
  · intro p hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    have he := (cellIcc183 D s ρ hn p).mp hp
    rw [div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,one_mul]
    exact ⟨⟨(div_lt_div_of_pos_right (lt_mul_of_one_lt_left hs hρ) hb).trans_le he.1,he.2⟩,hc⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ioc315
#print axioms Erdos366.Skeleton.Neutral.band315
#print axioms Erdos366.Skeleton.Neutral.envelope315
