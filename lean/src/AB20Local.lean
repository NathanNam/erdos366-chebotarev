import AB20Value
import AB20Jet
import AB20Constants
import R68Source

namespace Erdos366.Scalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val

open Erdos366.Scale Erdos366.Tile
variable {s : Set ℝ} {n J j : ℕ} {f f' : ℝ → ℝ} (σ : E ≃ₐ[ℚ] E)
local notation "top₀" => Rho.top v.resPrime n L d

/-- Monotonicity in the actual profile follows from the supremum law,
at the precision and order already selected for that profile. -/
theorem smaller (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hj : j ≤ J)
    (hL : J+n-1 ≤ L) (hd : L < d) (hs : IsBand s)
    (hf : Admissible s top₀ f) (hg : Admissible s top₀ f') (hle : f' ≤ f) :
    arithmetic Z I e σ b j L d f' ≤ arithmetic Z I e σ b j L d f := by
  have hx := (profile_laws Z I e σ b hκ hJ hn hj hL hd hs hf.1 hf.2.1 hf.2.2).2.2 f'
    hg.1 hg.2.1 hg.2.2
  rw [sup_eq_left.mpr hle] at hx
  exact le_sup_right.trans_eq hx.symm

/-- Pull the unit and nonunit rules in 6.8(ii) back along the actual
local projection. No injectivity of that projection is needed. -/
theorem one_loss (hf0 : ∀ u, 0 ≤ f u) (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hj : j ≤ J) (hj' : 1 ≤ j)
    (hL : J+n-1 ≤ L) (hd : L < d) (hs : IsBand s) (hf : Admissible s top₀ f)
    (hP : 0 < P) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ (j:ℝ) * valP v.resPrime P ∧
      arithmetic Z I e σ b j L d (trim r f) ≤
        (arithmetic Z I e σ b j L d f).pull (up b) (times (fun _ => ModO E (p^L)) P) := by
  let G := branchOf (v := v) e σ
  let R : Type := IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G)
  obtain ⟨t,ht,h⟩ := scalars Z I e σ b hκ hJ hn hj hL hd hs hf
  have := finite_local G t ht ((Tile.place G).e * L)
  let W := LocalAlphabet G t ((Tile.place G).e * L)
  obtain ⟨_,_,D,hD,hu,hb⟩ := h
  have ht' : (fun _ : Z.ι => AddMonoidHom.mulLeft (P:W)) = times (fun _ => W) P := by
    funext i
    ext x
    change (P:W)*x = P • x
    rw [nsmul_eq_mul]
  rcases nat_cases G hP with ⟨hz,hunit⟩|hge
  · have eunit : IsUnit (P:W) := by
      simpa only [map_natCast] using hunit.map (Ideal.Quotient.mk (Ideal.span
        ({t^((Tile.place G).e * L)} : Set R)))
    have hh := hu _ eunit
    rw [ht'] at hh
    have hztrim : trim 0 f = f := by
      funext x
      simp only [trim,zero_div,sub_zero]
      exact max_eq_right (hf0 x)
    refine ⟨0,le_rfl,mul_nonneg (Nat.cast_nonneg _) (valP_nonneg _ _),?_⟩
    rw [hztrim,← hD f hf,times_natural,hh]
  · have r0 := digit_pos G
    let r := localHeight G (P:R) + ((j:ℝ)-1) * Scale.digit G
    have rnonneg : 0 ≤ r := by
      unfold r
      rw [localHeight_nat G hP]
      exact add_nonneg (nat_nonneg G hP)
        (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj')) r0.le)
    refine ⟨r,rnonneg,?_,?_⟩
    · unfold r valP
      rw [localHeight_nat G hP]
      have hle := mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr
        (show (1:ℝ) ≤ j by exact_mod_cast hj'))
      linarith
    have hnr : (P:R) ≠ 0 := by
      intro hz
      have hl : localHeight G (P:R) = 0 := by rw [hz]; simp [localHeight]
      rw [localHeight_nat G hP] at hl
      exact (r0.trans_le hge).ne hl.symm
    have hx := (hb hj' (P:R) hnr).1
    rw [map_natCast,ht'] at hx
    rw [← hD f hf,← hD _ (trim_admissible hf rnonneg),times_natural]
    exact Probe.pull_mono _ hx

end
end Erdos366.Scalar
