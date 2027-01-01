import VolEnd

/-! Fixing a companion does not constrain the approximating packet rows.
The symmetric orders increase weakly with the exponent of the first line.
A determinant-one change of companion can therefore only add basis vectors
already present at a given level, in the very same priority block. -/
namespace Global366.SlotEnergy.Component
open SymStep GainLink.Packet Finset Submodule Filter
open scoped Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {K P S L : Type} [Field K] [NumberField K] [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y c d c' d' : K} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}

theorem comp_change (S : Type) [Fintype S] (n : ℕ) (g : Aut K)
    (hd : x*d-y*c=1) (hd' : x*d'-y*c'=1) :
    monomials S n 1 0 (c'*d-d'*c) 1 g * monomials S n x y c d g =
      monomials S n x y c' d' g := by
  have hc : (c'*d-d'*c)*x+c=c' := by linear_combination c' * hd - c * hd'
  have he : (c'*d-d'*c)*y+d=d' := by linear_combination d' * hd - d * hd'
  unfold monomials
  rw [Matrix.fromBlocks_multiply,powerMatrix_mul]
  simp only [map_one,map_zero,one_mul,zero_mul,add_zero,zero_add,Matrix.zero_mul,
    Matrix.mul_zero,← map_mul,← map_add,hc,he]

omit [Fintype S] in
theorem comp_support (f : S → Profile (Aut K)) (n : ℕ) (g : Aut K) (u : ℝ)
    (v : K) (i j : Coord n S) (h : monomials S n 1 0 v 1 g i j ≠ 0) :
    block j = block i ∧ finalOrders f n g u i ≤ finalOrders f n g u j := by
  have hb : block j = block i := by
    by_contra he
    exact h (mono_other g i j (Ne.symm he))
  refine ⟨hb,?_⟩
  cases i with
  | inr s =>
    cases j with
    | inl j => simp [block] at hb
    | inr t =>
      have hs : t = s := Option.some.inj hb
      subst t
      exact le_rfl
  | inl i =>
    cases j with
    | inr s => simp [block] at hb
    | inl j =>
      have hi : i.val ≤ j.val := by
        by_contra! hji
        apply h
        simp only [monomials,Matrix.fromBlocks_apply₁₁,map_zero,powerMatrix,Matrix.of_apply]
        exact entry_triangular n _ _ _ _ _ hji
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

def compSpace (f : S → Profile (Aut K)) (n : ℕ) (r : Option S → ℕ)
    (x y c d : K) (g : Aut K) (u : ℝ) (k t : ℕ) :=
  span K {v | ∃ i, k ≤ finalOrders f n g u i ∧ priorities n r i = t ∧
    (monomials S n x y c d g).row i = v}

theorem comp_le (f : S → Profile (Aut K)) (n : ℕ) (r : Option S → ℕ)
    (g : Aut K) (u : ℝ) (k t : ℕ) (hd : x*d-y*c=1) (hd' : x*d'-y*c'=1) :
    compSpace f n r x y c' d' g u k t ≤ compSpace f n r x y c d g u k t := by
  apply span_le.mpr
  rintro _ ⟨i,hi,hp,rfl⟩
  let A := monomials S n 1 0 (c'*d-d'*c) 1 g
  let B := monomials S n x y c d g
  have hx : (monomials S n x y c' d' g).row i = ∑ j, A i j • B.row j := by
    rw [← comp_change S n g hd hd']
    funext l
    change (A*B) i l = _
    simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [hx]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hz : A i j = 0
  · rw [hz,zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨he,hq⟩ := comp_support f n g u (c'*d-d'*c) i j hz
  exact Submodule.smul_mem _ _ (subset_span ⟨j,hi.trans hq,(congrArg r he).trans hp,rfl⟩)

theorem comp_eq (f : S → Profile (Aut K)) (n : ℕ) (r : Option S → ℕ)
    (g : Aut K) (u : ℝ) (k t : ℕ) (hd : x*d-y*c=1) (hd' : x*d'-y*c'=1) :
    compSpace f n r x y c' d' g u k t = compSpace f n r x y c d g u k t :=
  le_antisymm (comp_le f n r g u k t hd hd') (comp_le f n r g u k t hd' hd)

/-- Keep exactly the original packet rows, priorities and order profiles. -/
def Plan.withComp (J : Plan x y n q f) (hd' : x*d'-y*c'=1) : Plan x y n q f where
  old := J.old
  r := J.r
  unique := J.unique
  c := c'
  d := d'
  det := hd'
  free := J.free
  grades g u hu k hk t := (J.grades g u hu k hk t).trans (comp_eq f n J.r g u k t hd' J.det)

omit [Fintype P] in
theorem Plan.withComp_data (J : Plan x y n q f) (hd' : x*d'-y*c'=1) :
    (J.withComp hd').old = J.old ∧ (J.withComp hd').r = J.r ∧
    (J.withComp hd').c = c' ∧ (J.withComp hd').d = d' := ⟨rfl,rfl,rfl,rfl⟩

/-- Fix the companion across an arbitrary sequence, preserving every
packet coefficient and priority. This does not change the limit X. -/
theorem Inputs.fix_comp (D : Inputs x y P S L n) (F : ℕ → D.Plans) :
    ∃ G : ℕ → D.Plans, (∀ l, (G l).c = D.flag.c) ∧ (∀ l, (G l).d = D.flag.d) ∧
      (∀ l, (G l).old = (F l).old) ∧ ∀ l, (G l).r = (F l).r :=
  ⟨fun l => (F l).withComp D.flag.det, fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩


end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.comp_eq
#print axioms Global366.SlotEnergy.Component.Plan.withComp
#print axioms Global366.SlotEnergy.Component.Plan.withComp_data
#print axioms Global366.SlotEnergy.Component.Inputs.fix_comp
