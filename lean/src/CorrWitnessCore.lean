import CorrWitness
import BandPrimitiveLabel

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Corr
open BandArch

variable {Y : Profile ℕ} {b : ℕ}

theorem Variation.of_count (hy : SmallAt Y b) (w : ℝ → ℝ) (C : ℝ)
    (hw : Monotone w) (hc : 0 ≤ C) (hw1 : 1 ≤ w 1)
    (hu : ∀ v : ℝ, 1 ≤ v → w v ≤ C*v)
    (hd : ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      |(Y b y : ℝ) - (Y b x : ℝ)| ≤ w y - w x) :
    Variation Y b := by
  refine ⟨fun v => if 1 ≤ v then w v else 0,C,?_,?_,hc,?_,?_⟩
  · intro x y h
    dsimp only
    by_cases hx : 1 ≤ x
    · rw [ite_eq_left hx,ite_eq_left (hx.trans h)]
      exact hw h
    · rw [ite_eq_right hx]
      split
      · rename_i h'
        exact zero_le_one.trans (hw1.trans (hw h'))
      · exact le_rfl
  · exact fun v hv => ite_eq_right (not_le.mpr hv)
  · intro v hv
    dsimp only
    rw [ite_eq_left hv]
    exact hu v hv
  · intro x y hx hxy
    dsimp only
    by_cases hx' : 1 ≤ x
    · rw [ite_eq_left hx',ite_eq_left (hx'.trans hxy)]
      exact hd x y hx' hxy
    · have hy' := hx.trans_le hxy
      rw [ite_eq_right hx',hy.2 x hx (lt_of_not_ge hx'),Nat.cast_zero,sub_zero,sub_zero,
        abs_of_nonneg (by positivity)]
      split
      · rename_i hv
        exact (show (Y b y:ℝ) ≤ 1 by exact_mod_cast hy.1 _ hy').trans (hw1.trans (hw hv))
      · rename_i hv
        rw [hy.2 _ hy' (lt_of_not_ge hv),Nat.cast_zero]

def jumpCount (s c v : ℝ) : ℝ := (⌊s*v+c⌋:ℤ)

theorem jumpCount_mono {s : ℝ} (hs : 0 ≤ s) (c : ℝ) : Monotone (jumpCount s c) := by
  intro x y hxy
  exact Int.cast_le.mpr (Int.floor_mono (add_le_add_left (mul_le_mul_of_nonneg_left hxy hs) c))

theorem jumpCount_upper {s : ℝ} (hs : 0 ≤ s) (c v : ℝ) :
    jumpCount s c v - jumpCount s c 1 ≤ s*v + 1 := by
  unfold jumpCount
  linarith only [Int.floor_le (s*v+c),Int.lt_floor_add_one (s*1+c),hs]

theorem jumpCount_delta {s : ℝ} (hs : 0 ≤ s) (c : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    jumpCount s c y = jumpCount s c x ∨
      1 ≤ jumpCount s c y - jumpCount s c x := by
  have h : ⌊s*x+c⌋ ≤ ⌊s*y+c⌋ := Int.floor_mono (add_le_add_left (mul_le_mul_of_nonneg_left hxy hs) c)
  unfold jumpCount
  rcases h.eq_or_lt with h'|h'
  · exact Or.inl (by rw [h'])
  · right
    exact_mod_cast (show (1:ℤ) ≤ ⌊s*y+c⌋ - ⌊s*x+c⌋ by omega)

end Corr
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms Variation.of_count
#print axioms jumpCount_mono
#print axioms jumpCount_upper
#print axioms jumpCount_delta
