import W68BackWin

namespace Erdos366.First
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {n J L m : ℕ} {b : Set ℝ}
open Erdos366.Sep Erdos366.Raise
variable (I : Sector)
variable (φ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i)

/-- Lower bound recovered by reading the p natural digits on a subperiod. -/
theorem first_lower
    (hφ : ∀ t : ℕ, ∀ᶠ i in Z.U, φ i (t : ModO E (p^L)) = (t : Out Z L i))
    (hκ : 0 < κ) (hn : 1 ≤ n) (hl : n ≤ L)
    (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f)
    {s : Set ℝ} (hi : Inside p s) (hs : ∀ r, 0 < r → r ∉ s → f r = 0) :
    BProbe.scale Z.U I (∫ r in b, f r ∂logHaar) ≤ (firstWin (E := E) Z I L f φ).len := by
  have hu : ∀ᶠ j in Z.U, ∀ x : ZMod p,
      φ j (x.val : ModO E (p^L)) = (x.val : Out Z L j) :=
    by
      have h : ∀ᶠ j in Z.U, ∀ x ∈ (Finset.univ : Finset (ZMod p)),
          φ j (x.val : ModO E (p^L)) = (x.val : Out Z L j) :=
        (Filter.eventually_all_finset _).mpr fun x _ => hφ x.val
      exact h.mono fun _ hh x => hh x (Finset.mem_univ _)
  have hd := inv_pos.mpr hκ
  let g := fun r => f (κ⁻¹*r)
  have hg : Window 0 g := hf.1.dilate hd
  have ht : ∀ r, 0 < r → r ∉ (fun x => κ⁻¹*x) ⁻¹' s → g r = 0 :=
    fun r hr => hs _ (mul_pos hd hr)
  have hw : (Z.win I .id 0 g).len = BProbe.scale Z.U I (∫ r in b, f r ∂logHaar) := by
    rw [← Probe.cap_zero,Z.win_cap_zero hg,BProbe.scale_apply]
    unfold g
    rw [logHaar_integral_mul hd,band_area hb hf.2.1]
    change Asymptotic.const Z.U (Nat.card Unit * I.mass * _) = _
    simp
  rw [← hw,← digit_saturation Z hg (hi.dilate hd) ht I]
  let d := fun (_ : Z.ι) (x : ZMod p) => (x.val : ModO E (p^L))
  let lab := fun j (c : ZMod p) => (c.val : Z.R j)
  have hfloor : Probe.tap 0 ≤ firstWin (E := E) Z I L f φ :=
    Probe.tap_le_pull _ _ _
  refine le_trans (read_compare (Z.win I .id 0 g) (firstWin (E := E) Z I L f φ) lab d ?_)
    (read_bound (firstWin (E := E) Z I L f φ) hfloor d)
  intro Ω x hty hat hx
  unfold firstWin at hx
  have hy : Ω.Has (Probe.tap 0 : Probe Z.series I Z.R) (fun j ω => lab j (x j ω)) :=
    World.has_tap.mpr ⟨hty.map lab,hat.map lab⟩
  have he := ordinary_back Z I hκ hn hl hb hf
  simp only [div_eq_inv_mul] at he
  unfold g
  rw [← he]
  refine World.has_pull.mpr ⟨hy,?_⟩
  refine (World.has_pull.mp hx).2.congr (hu.mono fun j hj => funext fun ω => ?_)
  change φ j ((x j ω).val : ModO E (p^L)) = Red.mk (p^L) ((x j ω).val : Z.R j)
  rw [map_natCast (Red.mk (p^L))]
  exact hj (x j ω)

end
end Erdos366.First
