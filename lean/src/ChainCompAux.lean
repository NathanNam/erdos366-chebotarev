import ChainComp

/-! At an unmarked frequency the entire symmetric level is present or
absent. Use the standard pair there as in E2. Remove any synchronization
condition on the companions of a sequence witnessing IdealBounds. -/
namespace Global366.SlotEnergy.Component
open SymStep GainLink.Packet Finset Submodule
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
variable {K P S L : Type} [Field K] [NumberField K] [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y c d : K} {g : Aut K} {u : ℝ}

omit [Fintype S] in
theorem equal_orders (f : S → Profile (Aut K)) (n : ℕ) (i j : Coord n S)
    (h : block j = block i) (ha : orderAt (1/u) = 0) :
    finalOrders f n g u j = finalOrders f n g u i := by
  cases i with
  | inr s =>
    cases j with
    | inl j => simp [block] at h
    | inr t =>
      have hs : t=s := Option.some.inj h
      subst t
      rfl
  | inl i =>
    cases j with
    | inr s => simp [block] at h
    | inl j => simp only [finalOrders,Sum.elim_inl,Orders.order,ha,zero_mul]

private theorem flat_le (f : S → Profile (Aut K)) (n : ℕ) (r : Option S → ℕ)
    (x y c d a b z w : K) (k t : ℕ) (ha : orderAt (1/u) = 0)
    (A : Matrix (Coord n S) (Coord n S) K)
    (hA : ∀ i j, block i ≠ block j → A i j = 0)
    (hm : A * monomials S n x y c d g = monomials S n a b z w g) :
    compSpace f n r a b z w g u k t ≤ compSpace f n r x y c d g u k t := by
  apply span_le.mpr
  rintro _ ⟨i,hi,hp,rfl⟩
  let B := monomials S n x y c d g
  have hx : (monomials S n a b z w g).row i = ∑ j, A i j • B.row j := by
    rw [← hm]
    funext l
    change (A*B) i l = _
    simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [hx]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases he : block j = block i
  · have hq := equal_orders (g:=g) f n i j he ha
    exact Submodule.smul_mem _ _ (subset_span ⟨j,hi.trans hq.ge,(congrArg r he).trans hp,rfl⟩)
  rw [hA i j (Ne.symm he),zero_smul]
  exact Submodule.zero_mem _

theorem comp_standard (f : S → Profile (Aut K)) (n : ℕ) (r : Option S → ℕ)
    (g : Aut K) (k t : ℕ) (hd : x*d-y*c=1) (ha : orderAt (1/u) = 0) :
    compSpace f n r x y c d g u k t = compSpace f n r 1 0 0 1 g u k t := by
  have hI : monomials S n (1:K) 0 0 1 g = 1 := by
    ext i j
    cases i <;> cases j <;> simp [monomials,powerMatrix,entry_one,Matrix.one_apply,Fin.ext_iff]
  apply le_antisymm
  · refine flat_le f n r _ _ _ _ _ _ _ _ k t ha (monomials S n x y c d g) (mono_other g) ?_
    rw [hI,Matrix.mul_one]
  · refine flat_le f n r _ _ _ _ _ _ _ _ k t ha (monomials S n d (-y) (-c) x g) (mono_other g) ?_
    have hd' : d*x-(-y)*(-c)=1 := by linear_combination hd
    have he := invert_head S n g hd'
    rwa [neg_neg,neg_neg,← hI] at he

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Filter
open scoped Topology

variable [IsGalois ℚ K]

def AnyCompBounds (x y : K) (C B T A H : ℝ) (m j M k n : ℕ) (η : ℝ) : Prop :=
  ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
    (D : Inputs x y P S L n) (F : ℕ → D.Plans) (X : (K →ₐ[ℚ] ℂ) → P → Coord n S → ℂ),
    (∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (X τ i j))) ∧
    D.Ideal X ∧
    (∀ τ, Inputs.idealHS2 X τ < (H * (n:ℝ)^m)^2) ∧
    (∑ t, R (counts D.marked t)) ≤ A * Module.finrank ℚ K * (n:ℝ)^2 ∧
    dispersion D.build.data (Module.finrank ℚ K) (fieldDisc K) ≤
      (T/n + η/4) * cubic K n ∧
    residue D.build.data (Module.finrank ℚ K) (fieldDisc K) ≤
      (B*j*k*(1+1/(n:ℝ))*(1/(n:ℝ)+1/(k:ℝ))^2 + η) * cubic K n ∧
    archError D.build.data (target K n) ≤
      (C*((j:ℝ)/M*(1+1/(n:ℝ))+(1/(n:ℝ)+1/(2*(j:ℝ)))^2) + η) * cubic K n



theorem any_comp_iff (x y : K) (C B T A H : ℝ) (m j M k n : ℕ) (η : ℝ) :
    AnyCompBounds x y C B T A H m j M k n η ↔ IdealBounds x y C B T A H m j M k n η := by
  constructor
  · rintro ⟨P,S,L,p,s,l,D,F,X,hX,rest⟩
    refine ⟨P,S,L,p,s,l,D,fun r => (F r).withComp D.flag.det,X,fun _ => rfl,fun _ => rfl,?_,rest⟩
    exact hX
  · rintro ⟨P,S,L,p,s,l,D,F,X,_,_,hX,rest⟩
    exact ⟨P,S,L,p,s,l,D,F,X,hX,rest⟩

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.comp_standard
#print axioms Global366.SlotEnergy.Component.any_comp_iff
