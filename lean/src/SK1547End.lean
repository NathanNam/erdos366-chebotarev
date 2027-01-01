import SK1547Actual
import SK267Sharp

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


open Erdos366.QuotientTerm Global366.GainLink.Packet
open Erdos366.UniformStep (grain pad grain_le pad_budget)
open scoped BigOperators NumberField
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem vector1547 (r : Run1530 d sys p₀ pr cap Z C shape current G)
    (path : List (Move1493Wide d G cap)) (hp : path.length < G) (j : Fin (G^2)) :
    let p := (offers1530 d sys p₀ pr cap Z C shape current r path j).p
    ∀ (a : Fin p.A) (c : Alphabet d),
      vectorCost267 d p a c ≤ (batch G:ℝ) * (allLength267 d p a c +
        p.out.mass * (Module.finrank ℚ E * residual267 d p a c (reserveDepth d p₀ G)
          + (Fintype.card L:ℝ) * eta1547 E C G)) := by
  intro p a c
  obtain ⟨hw,A,hc,ha⟩ := actual1547 d sys p₀ pr cap Z C shape current r path hp j a c
  have hm (i : L) : (p.tag i).mass / p.out.mass ≤ 1 + 0 := by
    rw [add_zero,div_le_one p.out.mass_pos]
    exact r.mass i
  have hC := zero_le_one.trans r.cond.one
  have he : 0 ≤ eta1547 E C G := by unfold eta1547 toll1547 grain; positivity
  have h := vectorWidth268 d p a c A (reserveDepth d p₀ G) 0 (eta1547 E C G) hw he hm hc ha
  simpa only [zero_mul,zero_add,add_zero,one_mul] using h

theorem tiny1547 (E : Type) [Field E] [NumberField E] (D C : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ t : ℝ, t ∈ Set.Icc 0 ((G:ℝ)^250) →
      t * (D * eta1547 E C G) ≤ 1/(G:ℝ)^51 := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), Erdos366.UniformStep.log_large 304,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (D * C * Fintype.card Gal(E/ℚ)))]
    with G hG hlog hsize
  intro t ht
  let δ := D * eta1547 E C G
  have hg : 0 < (G:ℝ) := Nat.cast_pos.mpr hG
  have hl : 1 ≤ Real.log G := le_trans (by norm_num) hlog
  have B := pad_budget (P:=0) hg hl (by simpa using hlog)
  rw [zero_add,zero_add,show (301:ℝ) = ((301:ℕ):ℝ) by norm_num,Real.rpow_natCast] at B
  have small : δ ≤ 1/(G:ℝ)^301 := by
    refine le_trans ?_ B
    unfold δ eta1547 toll1547
    have hn := mul_le_mul_of_nonneg_right hsize
      (show 0 ≤ (G:ℝ) * grain G from mul_nonneg hg.le (Real.exp_pos _).le)
    have le := mul_le_mul_of_nonneg_left (grain_le hl) (sq_nonneg (G:ℝ))
    have pos := mul_nonneg (sq_nonneg (G:ℝ)) (Erdos366.UniformStep.pad_pos G).le
    linarith only [hn,le,pos]
  refine (mul_le_mul_of_nonneg_left small ht.1).trans ?_
  refine (mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ 1 / (G:ℝ)^301)).trans_eq ?_
  rw [show (G:ℝ)^301 = (G:ℝ)^250 * (G:ℝ)^51 by rw [← pow_add]]
  field_simp

omit [IsGalois ℚ E] in
theorem cap1547 :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G)
      (path : List (Move1493Wide d G cap)), path.length < G → ∀ (j : Fin (G^2)),
      let p := (offers1530 d sys p₀ pr cap Z C shape current r path j).p
      ∀ (a : Fin p.A) (c : Alphabet d) (l : ℕ) (t : ℝ), t ∈ Set.Icc 0 ((G:ℝ)^250) →
        (∀ T : ScaledModel sys.v₀ 0, (pieceTap228 d p 0 t a c).read T ≤
          (tapped d p a c).read T ⊔ leaves267 d p a c T t) →
        pieceNet228 d p sys pr l t a c ≤ t * chargeWidth228 d p pr l (reserveDepth d p₀ G) a c +
          1/(G:ℝ)^51 := by
  filter_upwards [tiny1547 E (Fintype.card L:ℝ) C] with G small
  intro r path hp j p a c l t ht hV
  have he := vector1547 d sys p₀ pr cap Z C shape current r path hp j a c
  let δ := (Fintype.card L:ℝ) * eta1547 E C G
  have upper : pieceNet228 d p sys pr l t a c ≤
      t * chargeWidth228 d p pr l (reserveDepth d p₀ G) a c + t*δ := by
    have h := leafBill267 d p a c sys pr l ht hV
    rw [pieceNet228,bill228,div_le_iff₀ (mul_pos (batch_pos G) p.out.mass_pos),
      localCap228,cap267,cap267]
    change _ ≤ (t * ((Module.finrank ℚ E:ℝ) * (residual267 d p a c (reserveDepth d p₀ G) -
        Real.log (modulus pr l))) + t * δ) * _
    have hv : vectorCost267 d p a c ≤ (batch G:ℝ) * (allLength267 d p a c +
        p.out.mass * (Module.finrank ℚ E * residual267 d p a c (reserveDepth d p₀ G) + δ)) := he
    have h' := mul_le_mul_of_nonneg_right hv ht.1
    unfold allLength267 at h h'
    linarith only [h,h']
  exact upper.trans (add_le_add le_rfl (small t ht))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.vector1547
#print axioms Erdos366.Skeleton.Neutral.tiny1547
#print axioms Erdos366.Skeleton.Neutral.cap1547
