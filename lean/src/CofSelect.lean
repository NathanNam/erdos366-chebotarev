import CofTop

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

omit [IsGalois ℚ F] in
theorem best_exists (ap : 0 < a) (bp : 0 < b) (adj : a+1=b ∨ b+1=a) (hr : RootList a b R)
    (hL : Lifts (orient a b) M R e Z U) : ∃ V, Best (support a b) Z U V := by
  have he (z : ℂ) : Read366.evalInt z (coverPoly (orient a b)) = ∏ i, (z-e (U i)) := by
    simp only [hL.2.2,hr.poly]
  have hout (p : Nat.Primes) (hp : p ∉ support a b) : Outside Idx (coverPoly (orient a b)) p := by
    have hx : p.val ∉ primes a b := fun hh => hp (mem_subtype.mpr hh)
    simp only [primes,mem_insert,mem_union,not_or] at hx
    have pp := p.prop.two_le
    have z {r : ℕ} (hr : 0<r) (hf : p.val ∉ r.primeFactors) : r.factorization p.val=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hh => hf (Nat.mem_primeFactors.mpr ⟨p.prop,hh,hr.ne'⟩))
    obtain ⟨h1,h2'⟩ := orientation p ap bp adj
    rw [z ap hx.2.2.1,Nat.cast_zero] at h1
    rw [z bp hx.2.2.2,Nat.cast_zero] at h2'
    exact unweighted (by omega) h1 h2' rfl
  have ho (i : Idx) : Off (support a b) (lhsMark U i) (rhsMark Z U i) :=
    fun p hp v => off_list e _ U he Z (lifts_zeta hL) p v (hout p hp) i
  choose W hw using fun i => top_exists (nr_lifts hr hL i) (ho i)
  exact ⟨W,hw⟩

/-- All choices are existential, including the tuple of locally maximizing
tests, the common degree and the records. Only the final mean deficit
inequality is omitted when testing feasibility. -/
def Selected (a b : ℕ) (ε : ℝ) (target : ℝ → Prop) : Prop :=
  ∃ R, RootList a b R ∧ ∃ M : ℕ, M.Prime ∧
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (f : E →ₐ[ℚ] ℂ) (z : E) (u : Idx → E), Lifts (orient a b) M R f z u ∧
  ∃ (V : Idx → Family E), Best (support a b) z u V ∧
  ∃ (n : ℕ) (w v : Idx → ℝ), 0 < n ∧ Even n ∧
    (∀ i, Recorded (lhsMark u i) (rhsMark z u i) (V i) n (w i) (v i)) ∧
    meanDeficit z u V w ≤ ε ∧ target (meanDeficit z u V v)

def Certificate (a b : ℕ) (ε τ : ℝ) : Prop :=
  Selected a b ε (fun r => r ≤ τ)

theorem cert_of_once (ap : 0 < a) (bp : 0 < b) (adj : a+1=b ∨ b+1=a)
    (h : Once a b ε τ) : Certificate a b ε τ := by
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,hv⟩ := h
  obtain ⟨W,hw⟩ := best_exists ap bp adj hr hl
  exact ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,W,hw,hv W hw.allowed⟩

theorem cert_of_length (hc : LengthComparison) (ha : 36 ≤ a) (bp : 0 < b)
    (adj : a+1=b ∨ b+1=a) (he : 0 < ε) (ht : 0 ≤ τ) : Certificate a b ε τ :=
  cert_of_once (by omega) bp adj (once_of_length hc ha b he ht)

theorem feasible (ha : 36 ≤ a) (bp : 0 < b) (adj : a+1=b ∨ b+1=a) (he : 0 < ε) :
    Selected a b ε (fun _ => True) := by
  obtain ⟨R,hr⟩ := root_list ha b
  obtain ⟨m₀,hcst⟩ := large_costs hr he
  obtain ⟨M,hM,hp⟩ := Nat.exists_infinite_primes m₀
  obtain ⟨E,ff,nf,gf,f,z,u,hl⟩ := common_lifts hr hp
  obtain ⟨W,hw⟩ := best_exists (by omega) bp adj hr hl
  obtain ⟨n₀,hn⟩ := hcst M hM hp E f z u hl
  let n := (n₀+1)+(n₀+1)
  have ep : Even n := ⟨_,rfl⟩
  have pos : 0 < n := by unfold n; omega
  obtain ⟨v,hv⟩ := batch_exists hw.allowed (hn n (by unfold n; omega) pos ep)
  refine ⟨R,hr,M,hp,E,ff,nf,gf,f,z,u,hl,W,hw,n,fun _ => ε,v,pos,ep,hv,?_,trivial⟩
  rw [meanDeficit,sum_const,nsmul_eq_mul]
  have hh := card_le_univ (active z u W)
  rw [cardIdx] at hh
  have hh' : ((active z u W).card:ℝ) ≤ 24 := by exact_mod_cast hh
  linarith only [mul_le_mul_of_nonneg_right hh' he.le]

#check cert_of_length
#check feasible

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms best_exists
#print axioms Selected
#print axioms Certificate
#print axioms cert_of_once
#print axioms cert_of_length
#print axioms feasible
