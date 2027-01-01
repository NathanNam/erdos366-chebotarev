import FieldMean
import FieldAny

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] {a b M : ℕ} {R : Idx → ℂ}
  {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ} {V : Idx → Family F}
  {x y : F} {A : ℤ} {p : Nat.Primes} {δ : ℝ}

theorem arbitrary_field (ha : 36 ≤ a) (hz : Z^2+Z+1=0)
    (he : ∀ z : ℂ, Read366.evalInt z (coverPoly (orient a b)) = ∏ i, (z-e (U i))) :
    peakMean (primeSet a b) Z U = traceValue a b :=
  (realizes_any ha hz he).mean

theorem field_independent {K : Type} [Field K] [NumberField K]
    {f : K →ₐ[ℚ] ℂ} {W : K} {T : Idx → K}
    (h : Realizes a b e Z U) (k : Realizes a b f W T) :
    peakMean (primeSet a b) Z U = peakMean (primeSet a b) W T :=
  h.mean.trans k.mean.symm

theorem peak_iff_value (ha : 36 ≤ a) :
    PeakAt a δ ↔ traceValue a (a-1) ≤ δ := by
  constructor
  · rintro ⟨R,hr,M,_,E,ff,nf,gf,f,z,u,hl,h⟩
    exact (realizes_of_lifts hr hl).mean.symm.trans_le h
  intro hh
  obtain ⟨R,hr⟩ := root_list ha (a-1)
  obtain ⟨K,fk,nk,gk,f,z,u,hl⟩ := common_lifts hr Nat.prime_two
  exact ⟨R,hr,2,Nat.prime_two,K,fk,nk,gk,f,z,u,hl,(realizes_of_lifts hr hl).mean.trans_le hh⟩

theorem Realizes.stable [IsGalois ℚ F] (h : Realizes a b e Z U)
    (ap : 0 < a) (bp : 0 < b) (adj : a+1=b ∨ b+1=a)
    (hv : Best (primeSet a b) Z U V) :
    traceValue a b ≤ gapSum Z U V/24 := by
  rw [← h.mean]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ =>
    peak_stable (h.nr i) (h.outside ap bp adj i) (hv i))) (by norm_num)

def AnyGap (a b : ℕ) (δ : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), z^2+z+1=0 ∧
  (∀ w : ℂ, Read366.evalInt w (coverPoly (orient a b)) = ∏ i, (w-f (u i))) ∧
  ∃ V, Best (primeSet a b) z u V ∧ gapSum z u V / 24 ≤ δ

theorem any_of_gap (hc : GapBound a b δ) : AnyGap a b δ := by
  obtain ⟨R,hr,M,_,E,ff,nf,gf,f,z,u,hl,W,hw,hg⟩ := hc
  have h := realizes_of_lifts hr hl
  exact ⟨E,ff,nf,gf,f,z,u,h.zeta,h.poly,W,hw,hg⟩

theorem value_of_any (ha : 36 ≤ a) (bp : 0 < b)
    (adj : a+1=b ∨ b+1=a) (hc : AnyGap a b δ) : traceValue a b ≤ δ := by
  obtain ⟨E,ff,nf,gf,f,z,u,hz,he,W,hw,hg⟩ := hc
  exact ((realizes_any ha hz he).stable (by omega) bp adj hw).trans hg

theorem value_of_length (hc : LengthComparison) (ha : 36 ≤ a) (bp : 0 < b)
    (adj : a+1=b ∨ b+1=a) : traceValue a b ≤ 0.023835 := by
  by_contra! h
  have hp : 0 < (traceValue a b - 0.023835)/2 := by linarith only [h]
  have ht := value_of_any ha bp adj (any_of_gap (gap_of_length hc ha bp adj hp))
  linarith only [ht,h]

#check field_independent
#check peak_iff_value
#check value_of_length

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms arbitrary_field
#print axioms field_independent
#print axioms peak_iff_value
#print axioms Realizes.stable
#print axioms AnyGap
#print axioms any_of_gap
#print axioms value_of_any
#print axioms value_of_length
