import JetEnd

/-! A single cell at each finite place. Both rows are the assigned rows
in flag coordinates. The companion is fixed by the presentation. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y c d : K} {T : Family K}

namespace Source

def inFlag (f : Fontaine93.Flag) (x y c d : K) : Quad K :=
  ⟨(f.l:K)*x - f.k*y, (f.i:K)*y - f.j*x,
    (f.l:K)*c - f.k*d, (f.i:K)*d - f.j*c⟩

omit [NumberField K] [IsGalois ℚ K] in
theorem inFlag_det (f : Fontaine93.Flag) (h : x*d-y*c = 1) :
    (inFlag f x y c d).det = 1 := by
  rw [show (inFlag f x y c d).det =
    ((f.i:K)*f.l - f.j*f.k) * (x*d-y*c) by unfold inFlag Quad.det; dsimp only; ring]
  rw [f.det_cast,h,one_mul]

omit [IsGalois ℚ K] in
theorem matrix_poly (m : Quad K) (h : m.det = 1) :
    ∃ z : K, ∃ Q : Quad ℚ[X], aeval z Q.det = 1 ∧
      aeval z Q.a = m.a ∧ aeval z Q.b = m.b ∧ aeval z Q.c = m.c ∧ aeval z Q.d = m.d := by
  obtain ⟨z,hz⟩ := mark_generator K
  obtain ⟨a,ha⟩ := hz m.a
  obtain ⟨b,hb⟩ := hz m.b
  obtain ⟨c,hc⟩ := hz m.c
  obtain ⟨d,hd⟩ := hz m.d
  refine ⟨z, ⟨a,b,c,d⟩, ?_,ha,hb,hc,hd⟩
  simpa only [Quad.det,map_sub,map_mul,ha,hb,hc,hd] using h

def Exact (B : AtPrime p K (Module.finrank ℚ K) n)
    (v : PPlace K p.val) (t : Test p) (x y c d : K) : Prop :=
  RepresentsTest B x y v t ∧ B.count = 1 ∧
  ∀ j i, let I := B.rows j
         let m := inFlag t.f x y c d
         aeval (I.generator i) (I.polynomials i).a = atPlace p v m.a ∧
         aeval (I.generator i) (I.polynomials i).b = atPlace p v m.b ∧
         aeval (I.generator i) (I.polynomials i).c = atPlace p v m.c ∧
         aeval (I.generator i) (I.polynomials i).d = atPlace p v m.d

theorem exact_exists {v : PPlace K p.val} {t : Test p}
    (hf : Fits t (atPlace p v x) (atPlace p v y)) (h : x*d-y*c = 1) (n : ℕ) :
    ∃ B : AtPrime p K (Module.finrank ℚ K) n, Exact B v t x y c d := by
  let m := inFlag t.f x y c d
  obtain ⟨z,Q,hdet,ha,hb,hc,hd⟩ := matrix_poly m (inFlag_det t.f h)
  have hdef : DefinedOver K (fun _ : Fin 8 => atPlace p v z) :=
    fun _ => ⟨(atPlace p v).toRingHom,z,rfl⟩
  have he : aeval (atPlace p v z) Q.det = 1 := by
    rw [aeval_algHom_apply,hdet,map_one]
  obtain ⟨I,hg,hq⟩ := input_exists (prism p) K (branches p K) _ hdef (fun _ => Q)
    (fun _ => he) (max 2 (3*n))
  let B : AtPrime p K (Module.finrank ℚ K) n :=
    ⟨prism p,branches p K,1,fun _ => I,fun _ => 0,
      fun j => measurable_const (measurableSet_singleton j),t.w * Real.log p.val,
        mul_nonneg hf.2.1 (Real.log_natCast_nonneg _)⟩
  have hx (i : Fin 8) :
      aeval (I.generator i) (I.polynomials i).a = atPlace p v m.a ∧
      aeval (I.generator i) (I.polynomials i).b = atPlace p v m.b ∧
      aeval (I.generator i) (I.polynomials i).c = atPlace p v m.c ∧
      aeval (I.generator i) (I.polynomials i).d = atPlace p v m.d := by
    simp only [hg,hq,aeval_algHom_apply,ha,hb,hc,hd,and_self]
  refine ⟨B,⟨rfl,rfl,atPlace p v m.a,mark_chart hf,?_⟩,rfl,fun _ => hx⟩
  intro j i
  refine ⟨(hx i).1,(hx i).2.1.trans ?_⟩
  have hn : m.a ≠ 0 := hf.ratio.1
  have hz : t.s = atPlace p v (m.b/m.a) := hf.ratio.2
  rw [hz,← map_mul,mul_div_cancel₀ _ hn]

end Source

namespace Presentation
variable (D : Presentation x y P S L n)

def ExactFamily (Y : System K (Module.finrank ℚ K) n) (T : Family K) : Prop :=
  ∀ p v, Source.Exact (Y p v) v (T p v) x y D.form.c D.form.d

theorem exact_family (ht : Wdata x y T) :
    ∃ Y : System K (Module.finrank ℚ K) n, D.ExactFamily Y T := by
  choose Y hY using fun p v => Source.exact_exists (ht.1 p v) D.form.unimodular n
  exact ⟨Y,hY⟩

theorem represents {Y : System K (Module.finrank ℚ K) n} (h : D.ExactFamily Y T) :
    RepresentsFamily Y x y T := fun p v => (h p v).1

end Presentation

#print axioms Source.inFlag_det
#print axioms Source.matrix_poly
#print axioms Source.exact_exists
#print axioms Presentation.exact_family
#print axioms Presentation.represents
end
end Global366.SlotEnergy
