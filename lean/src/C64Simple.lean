import C64Period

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

def Inside (q : ℝ) (s : Set ℝ) : Prop :=
  ∃ D : Set ℝ, s ⊆ D ∧ IsBand D ∧ Covers q D ∧ logHaar.real D = Real.log q

theorem Inside.dilate {q a : ℝ} {s : Set ℝ} (h : Inside q s) (ha : 0 < a) :
    Inside q ((fun r => a*r) ⁻¹' s) := by
  obtain ⟨D,hs,hD,hc,hl⟩ := h
  refine ⟨_,preimage_mono hs,hD.dilate ha,hc.dilate ha,?_⟩
  rwa [Measure.real,logHaar_preimage_mul ha]

theorem inside_interval {q a : ℝ} (hq : 1 < q) (ha : 0 < a) :
    Inside q (Ico a (q*a)) := by
  refine ⟨_,Subset.rfl,isBand_Ico ha _,covers_Ico hq ha,?_⟩
  let D : Band := ⟨a,q*a,ha,lt_mul_of_one_lt_left ha hq⟩
  exact D.logHaar_real.trans (congrArg Real.log (mul_div_cancel_right₀ _ ha.ne'))

theorem rectangle {D : Set ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hD : IsBand D) (hc : Covers p D) (hlen : logHaar.real D = Real.log p)
    (l : Z.I → ZMod p → Z.B) (hl : ∀ i,
      (∀ x, l i x ∈ (Z.lab i).O) ∧
      (∀ x, (Z.lab i).av (l i x ^ Nat.card (ZMod p) - l i x) < 1) ∧
      (∀ x y, x ≠ y → (Z.lab i).av (l i x - l i y) = 1)) :
    let Q := Z.win I .id 0 (rise 0 t D)
    Q.len ≤ measureRead Q (fun j x => Z.red j (l j.1 x)) := by
  let P : Probe Z.series I (fun _ => ZMod p) := Probe.tap (up t)
  have hp : Probe.tap 0 ≤ P := Probe.tap_mono (by simpa using fun _ _ => ht)
  have card : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have he : (Z.win I .id 0 (rise 0 t D)).len = P.len := by
    rw [← Probe.cap_zero,← up_zero,Z.win_cap (hD.window_rise 0 t),
      integral_rise hD.measurable,Shape.card_id,Nat.cast_one,one_mul,max_eq_right ht,sub_zero,
      hlen,show P = Probe.tap (up t) from rfl,Probe.len_tap,Asymptotic.mk_const,Sector.dot_up,
      card,← mul_assoc,mul_right_comm]
  dsimp only
  rw [he,← read_id P hp]
  apply read_compare
  intro Ω x hx _ hw
  exact World.has_tap.mpr ⟨hx,Z.at_of_win hD ⟨1,one_pos,by rw [pow_one,card]⟩
    (by rw [card]; exact hc) l (.of_forall hl) hw⟩

theorem simple_labels (hf : Window 0 f) {s : Set ℝ} (hi : Inside p s)
    (hs : ∀ r, 0 < r → r ∉ s → f r = 0) (I : Sector) :
    ∃ label : ∀ j, ZMod p → Z.R j,
      measureRead (Z.win I .id 0 f) label = (Z.win I .id 0 f).len ∧
      ∀ᶠ j in Z.U, ∀ x, Red.mk p (label j x) = (x.val : Red p (Z.R j)) := by
  obtain ⟨D,hsub,hD,hc,hlen⟩ := hi
  obtain ⟨t,ht⟩ := hf.bdd
  have ht0 := (hf.le zero_lt_one).trans (ht 1 zero_lt_one)
  choose l hla hlb using fun i => Segre.labels (Z.lab i) (ZMod p)
  refine ⟨fun j x => Z.red j (l j.1 x),?_,?_⟩
  · apply read_interval (Z.tap_le_win_zero hf.toRadial)
      (Z.win_mono hf.toRadial (hD.window_rise 0 t).toRadial ?_)
    · exact rectangle Z ht0 hD hc hlen l hla
    intro r hr
    by_cases h : r ∈ D
    · rw [rise_of_mem _ _ h,max_eq_right ht0]
      exact ht r hr
    rw [rise_of_notMem _ _ h,hs r hr (mt (@hsub r) h)]
  have hv : ∀ᶠ j in Z.U, ∃ φ : ZMod p →+* Segre.Modp v.resPrime (Z.R j),
      ∀ x, Segre.modp v.resPrime (Z.red j (l j.1 x)) = φ x :=
    Z.eventually_iff.mpr (.of_forall hlb)
  filter_upwards [hv] with j hj
  obtain ⟨φ,hφ⟩ := hj
  intro x
  change Segre.modp v.resPrime _ = (x.val : Segre.Modp v.resPrime (Z.R j))
  rw [hφ,← map_natCast φ,ZMod.natCast_zmod_val]

end
end Erdos366.Columns
