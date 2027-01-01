import CofResult

/-! The certificate hypotheses of `CofResult` enter the final theorems only through
one number, the average stable gap of the selected maximizing tests. This file
states that weaker hypothesis, which mentions no presentation, degree or record,
and derives the two conditional conclusions from it. It also shows that every
certificate gives such a bound. Nothing here proves the bound. -/

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open VariableScan

/-- One root list, one field and one tuple of locally maximizing tests whose
stable gaps, averaged over the 24 marks, are at most `δ`. -/
def GapBound (a b : ℕ) (δ : ℝ) : Prop :=
  ∃ R, RootList a b R ∧ ∃ M : ℕ, M.Prime ∧
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Lifts (orient a b) M R f z u ∧
  ∃ (V : Idx → Family E), Best (support a b) z u V ∧ gapSum z u V / 24 ≤ δ

/-- A certificate bounds the average stable gap of its tests. -/
theorem gap_of_certificate {a b : ℕ} {ε τ : ℝ} (h : Certificate a b ε τ) :
    GapBound a b (0.023835 + ε + τ) := by
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,W,hw,n,w,v,hn,he,hb,h1,h2⟩ := h
  refine ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,W,hw,?_⟩
  have hh := card_le_univ (active z u W)
  rw [cardIdx] at hh
  have hh' : ((active z u W).card:ℝ) ≤ 24 := by exact_mod_cast hh
  linarith only [h1,h2,hh',flexible_bound (nr_lifts hr hl) hw.allowed hn he hb]

/-- At a neighbouring pair the tolerance is at most any such bound. -/
theorem gap_bound {a b : ℕ} {δ : ℝ} (ha : 2^60 ≤ a) (h : Neighbours a b)
    (hc : GapBound a b δ) : Review.tolerance a ≤ δ := by
  obtain ⟨R,hr,M,_,E,ff,nf,gf,f,z,u,hl,W,hw,hg⟩ := hc
  linarith only [best_gap h hr hl hw,hg,VariableScan.sharp_floor ha h]

/-- The bound `0.0514157` on the domain left by the full search excludes every solution. -/
theorem full_gap (hc : ∀ a, Domain 200 a → GapBound a (a-1) 0.0514157)
    (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hd := VariableScan.outside (k:=200) (by decide) scan hm h2 h3
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  have hb := gap_bound hd.2.2.2.1.le h (hc (m+1) hd)
  linarith only [hb,full_margin hd]

/-- The bound `0.023846` on the domain left by the smaller search excludes every solution. -/
theorem short_gap (hc : ∀ a, ShortInputs a → GapBound a (a-1) 0.023846)
    (scan : ShortScan) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hd := VariableScan.outside (k:=192) le_rfl (short_base scan) hm h2 h3
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  obtain ⟨x,y,z,hx,hy,hz,hs,he,hw⟩ := cube_full_factors (n:=m+1) (Nat.succ_pos m) h3
  have hw' : 7*2^192 < 6*Weighted93.weight (m+1) := by
    by_contra! hle
    rw [hw] at hle
    have hh := scan x y z hx hy hz hs (by omega) hle
    rw [← he,Nat.add_sub_cancel] at hh
    exact hh h2
  have hb := gap_bound hd.2.2.2.1.le h (hc (m+1) ⟨hd,hw'⟩)
  linarith only [hb,short_margin hw']

/-- The comparison by lengths gives the gap bound `0.023835 + ε` at every adjacent pair. -/
theorem gap_of_length (hc : LengthComparison) {a b : ℕ} (ha : 36 ≤ a) (bp : 0 < b)
    (adj : a+1=b ∨ b+1=a) {ε : ℝ} (he : 0 < ε) : GapBound a b (0.023835 + ε + 0) :=
  gap_of_certificate (cert_of_length hc ha bp adj he le_rfl)

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms gap_of_certificate
#print axioms gap_bound
#print axioms full_gap
#print axioms short_gap
#print axioms gap_of_length
