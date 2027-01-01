import TwelveStable

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Global366.Twelve OpenRange VariableScan
set_option exponentiation.threshold 2200

/-- One split list with local maximizing tests. No packet, degree, or energy data. -/
def Safe (a : ℕ) (δ : ℝ) : Prop :=
  ∃ R, RootList a (a-1) R ∧ ∃ M : ℕ, M.Prime ∧
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Lifts (orient a (a-1)) M R f z u ∧
  ∃ (V : Idx → Family E), Best (arithSet a) z u V ∧ gapSum z u V / 24 ≤ δ

variable {a : ℕ} {δ ε τ : ℝ}

theorem Safe.mono (h : Safe a ε) (he : ε ≤ δ) : Safe a δ := by
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,W,hw,hg⟩ := h
  exact ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,W,hw,hg.trans he⟩

theorem safe_direct (ha : 2^60 ≤ a) : Safe a (max 0 (majorant a)) := by
  obtain ⟨R,hr⟩ := root_list (show 36 ≤ a by omega) (a-1)
  obtain ⟨E,ff,nf,gf,f,z,u,hl⟩ := common_lifts hr Nat.prime_two
  obtain ⟨V,hv⟩ := best_exists (by omega) (by omega) (.inr (by omega)) hr hl
  exact ⟨R,hr,2,Nat.prime_two,E,ff,nf,gf,f,z,u,hl,V,hv,lifted_gap ha hr hl hv.allowed⟩

theorem safe_certificate (hc : Certificate a (a-1) ε τ) :
    Safe a (0.023835 + ε + τ) := by
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,W,hw,n,w,v,hn,he,hb,h1,h2⟩ := hc
  refine ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,W,hw,?_⟩
  have hh := card_le_univ (active z u W)
  rw [cardIdx] at hh
  have hh' : ((active z u W).card:ℝ) ≤ 24 := by exact_mod_cast hh
  linarith only [h1,hh',show meanDeficit z u W v ≤ τ from h2,
    flexible_bound (nr_lifts hr hl) hw.allowed hn he hb]

theorem safe_obstruction (ha : 2^60 ≤ a) (h : Neighbours a (a-1))
    (hs : Safe a δ) : Review.tolerance a ≤ δ := by
  obtain ⟨R,hr,M,_,E,ff,nf,gf,f,z,u,hl,V,hv,hg⟩ := hs
  linarith only [hg,best_gap h hr hl hv,sharp_floor ha h]

theorem beyond_square (h : Beyond (2^200) a) : 2^125 < a^2 := by
  have hw := Nat.pow_lt_pow_left h.2.2 (by decide : 5 ≠ 0)
  have ht : (2^125:ℕ)^8 < (a^2)^8 := by
    rw [← pow_mul,← pow_mul,show 125*8 = 200*5 by decide,pow_mul]
    exact hw.trans_le (weight_power h.1 h.2.1)
  exact lt_of_not_ge fun hh => ht.not_ge (Nat.pow_le_pow_left hh _)

theorem direct_tail (hs : ∀ a, Beyond (2^200) a → slack 200 a < majorant a →
    Safe a (slack 200 a)) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hd := beyond_of_scan (cut:=2^200) scan hm h2 h3
  have ha := large_of_weight hd.1 h3 (lt_trans (by decide) hd.2.2)
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  have hh : bitTolerance 200 ≤ slack 200 (m+1) := le_add_of_nonneg_right (le_max_left _ _)
  have hh' : Safe (m+1) (slack 200 (m+1)) := by
    rcases le_or_gt (majorant (m+1)) (slack 200 (m+1)) with hc|hc
    · exact (safe_direct ha.le).mono (max_le (by linarith only [bitTolerance_200,hh]) hc)
    · exact hs _ hd hc
  exact (slack_lt hd.1 hd.2.2).not_ge (safe_obstruction ha.le h hh')

theorem remaining_product (hr : SmallSupport) (hd : Beyond (2^200) a)
    (hh : slack 200 a < majorant a) : Cost.singleProduct a ^ 4 < a := by
  have hb : bitTolerance 200 ≤ slack 200 a := le_add_of_nonneg_right (le_max_left _ _)
  by_contra! h
  linarith only [fourth hr hd.2.1 (beyond_square hd) h,hh,hb,bitTolerance_200]

#check safe_direct
#check direct_tail

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms Safe
#print axioms Safe.mono
#print axioms safe_direct
#print axioms safe_certificate
#print axioms safe_obstruction
#print axioms beyond_square
#print axioms direct_tail
#print axioms remaining_product
