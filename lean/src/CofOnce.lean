import CofForce
import CofTest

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

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ} {ε τ : ℝ}
variable {a b M : ℕ} {R : Idx → ℂ} {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ}
  {V : Idx → Family F} {v : Idx → ℝ}

/-- One common lift suffices. Each tuple of tests only needs one common
even degree. The error allowances may vary by mark. -/
def Once (a b : ℕ) (ε τ : ℝ) : Prop :=
  ∃ R, RootList a b R ∧ ∃ M : ℕ, M.Prime ∧
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Lifts (orient a b) M R f z u ∧
    ∀ V, allowed (support a b) z u V →
      ∃ (n : ℕ) (w v : Idx → ℝ), 0 < n ∧ Even n ∧
        (∀ i, Recorded (lhsMark u i) (rhsMark z u i) (V i) n (w i) (v i)) ∧
        meanDeficit z u V w ≤ ε ∧ meanDeficit z u V v ≤ τ

theorem once_of_cofinal (hc : CofinalBound a b ε τ) (hp : 0 ≤ ε) : Once a b ε τ := by
  obtain ⟨R,hr,hm⟩ := hc
  obtain ⟨M,_,hM,E,ff,nf,gf,f,z,u,hl,hv⟩ := hm 0
  refine ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,?_⟩
  intro W hw
  obtain ⟨n,_,hn,he,v,hb,ht⟩ := hv W hw 0
  refine ⟨n,fun _ => ε,v,hn,he,hb,?_,ht⟩
  rw [meanDeficit,sum_const,nsmul_eq_mul]
  have hh := card_le_univ (active z u W)
  rw [cardIdx] at hh
  have hh' : ((active z u W).card:ℝ) ≤ 24 := by exact_mod_cast hh
  linarith only [mul_le_mul_of_nonneg_right hh' hp]

theorem once_of_length (hc : LengthComparison) (ha : 36 ≤ a) (b : ℕ) (he : 0 < ε)
    (ht : 0 ≤ τ) : Once a b ε τ :=
  once_of_cofinal (of_length hc ha b he ht) he.le

theorem flexible_bound (hnr : ∀ i, Nonrational (lhsMark U i) (rhsMark Z U i))
    {B : Finset Nat.Primes} (ha : allowed B Z U V) (hn : 0 < n) (he : Even n)
    {w : Idx → ℝ}
    (hv : ∀ i, Recorded (lhsMark U i) (rhsMark Z U i) (V i) n (w i) (v i)) :
    gapSum Z U V / 24 ≤ meanDeficit Z U V v + meanDeficit Z U V w +
        (active Z U V).card / (24:ℝ) * 0.023835 := by
  have h := sum_le_sum (s:=active Z U V) (fun i _ =>
    record_bound (hnr i) (ha i).1 hn he (hv i))
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  rw [sum_active,meanDeficit,meanDeficit]
  linarith only [h]

theorem tolerance_le (ha : 2^60 ≤ a) (h : Neighbours a b)
    (hc : Once a b ε τ) : Review.tolerance a ≤ 0.023835 + ε + τ := by
  obtain ⟨R,hr,M,_,E,ff,nf,gf,f,z,u,hl,hv⟩ := hc
  obtain ⟨W,hw,hg⟩ := forcing_tests ha h hr hl
  obtain ⟨n,w,v,hn,he,hb,h1,h2⟩ := hv W hw
  have hh := card_le_univ (active z u W)
  rw [cardIdx] at hh
  have hh' : ((active z u W).card:ℝ) ≤ 24 := by exact_mod_cast hh
  linarith only [hg,h1,h2,hh',flexible_bound (nr_lifts hr hl) hw hn he hb]

#check once_of_length
#check tolerance_le

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms Once
#print axioms once_of_cofinal
#print axioms once_of_length
#print axioms flexible_bound
#print axioms tolerance_le
