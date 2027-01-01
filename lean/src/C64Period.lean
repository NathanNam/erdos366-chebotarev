import C64Read
import C64Cover
import OAI.NumberTheory.Beal.Jets.Tap
import OAI.NumberTheory.Beal.Segre.Labels
import Mathlib.FieldTheory.Finite.GaloisField

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val

variable {F : Type} [Field F] [Finite F]
theorem period_cost {D : Band} {t : ℝ} (ht : 0 ≤ t)
    (hq : ∃ m : ℕ, 0 < m ∧ Nat.card F = p^m)
    (hc : Covers (Nat.card F) D) (hD : D.len = Real.log (Nat.card F))
    (l : Z.I → F → Z.B) (hl : ∀ i,
      (∀ x, l i x ∈ (Z.lab i).O) ∧
      (∀ x, (Z.lab i).av (l i x ^ Nat.card F - l i x) < 1) ∧
      (∀ x y, x ≠ y → (Z.lab i).av (l i x - l i y) = 1)) :
    let Q := Z.win I .id 0 (D.up 0 t)
    Q.len ≤ measureRead Q (fun j x => Z.red j (l j.1 x)) := by
  let P : Probe Z.series I (fun _ => F) := Probe.tap (up t)
  have hp : Probe.tap 0 ≤ P := Probe.tap_mono (by simpa using fun _ _ => ht)
  have he : (Z.win I .id 0 (D.up 0 t)).len = P.len := by
    rw [← Probe.cap_zero,← up_zero,ScaledModel.win_cap_up,max_eq_right ht,sub_zero,
      hD,show P = Probe.tap (up t) from rfl,Probe.len_tap,Asymptotic.mk_const,Sector.dot_up,mul_right_comm]
  dsimp only
  rw [he,← read_id P hp]
  apply read_compare
  intro Ω x hx _ hw
  exact World.has_tap.mpr ⟨hx,Z.at_of_win D.isBand hq hc l (.of_forall hl) hw⟩
theorem digit_cost (hf : Window 0 f) (I : Sector) :
    ∃ m : ℕ, ∃ label : ∀ j, GaloisField p m → Z.R j,
      measureRead (Z.win I .id 0 f) label = (Z.win I .id 0 f).len ∧
      ∀ᶠ j in Z.U, ∃ φ : GaloisField p m →+* Segre.Modp v.resPrime (Z.R j),
        ∀ x, Segre.modp v.resPrime (label j x) = φ x := by
  obtain ⟨m,D,t,hm,ht,hc,hD,hf'⟩ := envelope v.resPrime hf
  let F := GaloisField p m
  have hq : Nat.card F = p^m := GaloisField.card p m hm.ne'
  choose l hla hlb using fun i => Segre.labels (Z.lab i) F
  refine ⟨m,fun j x => Z.red j (l j.1 x),?_,Z.eventually_iff.mpr (.of_forall hlb)⟩
  apply read_interval (Z.tap_le_win_zero hf.toRadial)
    (Z.win_mono hf.toRadial (D.window_up 0 t).toRadial hf')
  apply period_cost Z ht ⟨m,hm,hq⟩ _ _ l hla
  · rw [hq,Nat.cast_pow]
    exact hc
  · rw [hq,Nat.cast_pow]
    exact hD

end
end Erdos366.Columns
