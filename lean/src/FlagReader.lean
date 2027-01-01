import FlagCanon

/-! Read the active coordinates directly in the monomial and scalar
bases. The matrix at a cut is unit lower triangular by blocks. -/
namespace Global366.SlotEnergy.Component
open SymStep GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {K P S : Type} [Field K] [NumberField K] [Fintype P] [Fintype S]
  {n : ℕ} {x y c d : K} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}
  {r : RowSystem K P S n q f}

def readAt (x y c d : K) (g : Aut K) (j : Coord n S) :
    (Coord n S → K) →ₗ[K] K where
  toFun v := ∑ i, v i * monomials S n d (-y) (-c) x g i j
  map_add' v w := by simp [add_mul,sum_add_distrib]
  map_smul' a v := by simp only [Pi.smul_apply,smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

theorem invert_head (S : Type) [Fintype S] (n : ℕ) (g : Aut K) (hd : x*d-y*c=1) :
    monomials S n x y c d g * monomials S n d (-y) (-c) x g = 1 := by
  have he : g.symm x * g.symm d - g.symm y * g.symm c = 1 := by
    rw [← map_mul,← map_mul,← map_sub,hd,map_one]
  have hm : powerMatrix n (g.symm x) (g.symm y) (g.symm c) (g.symm d) *
      powerMatrix n (g.symm d) (g.symm (-y)) (g.symm (-c)) (g.symm x) = 1 := by
    rw [map_neg,map_neg,powerMatrix_mul]
    rw [show g.symm x * g.symm d + g.symm y * -g.symm c = 1 by linear_combination he,
        show g.symm x * -g.symm y + g.symm y * g.symm x = 0 by ring,
        show g.symm c * g.symm d + g.symm d * -g.symm c = 0 by ring,
        show g.symm c * -g.symm y + g.symm d * g.symm x = 1 by linear_combination he]
    ext i j
    simp [powerMatrix,entry_one,Matrix.one_apply,Fin.ext_iff]
  unfold monomials
  rw [Matrix.fromBlocks_multiply,hm]
  simp

omit [Fintype S] in
theorem mono_other (g : Aut K) (i j : Coord n S) (h : block i ≠ block j) :
    monomials S n x y c d g i j = 0 := by
  cases i <;> cases j <;> simp_all [block,monomials]

theorem read_active (T : Triangular r x y) (g : Aut K) {u : ℝ} (hu : 0 < u)
    (i j : Coord n S) (hi : 0 < finalOrders f n g u i)
    (hp : T.priority (block i) ≤ T.priority (block j)) :
    readAt x y T.c T.d g j (r.finalRows g u i) = if i = j then 1 else 0 := by
  have he : (monomials S n x y T.c T.d g * monomials S n T.d (-y) (-T.c) x g) i j =
      if i = j then 1 else 0 := by rw [invert_head _ _ _ T.unimodular,Matrix.one_apply]
  refine Eq.trans ?_ he
  change (∑ l, r.finalRows g u i l * monomials S n T.d (-y) (-T.c) x g l j) = _
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : block l = block j
  · rcases hp.eq_or_lt with h₁|h₁
    · have h₂ : T.priority (block l) = T.priority (block i) := (congrArg T.priority h).trans h₁.symm
      have h₃ := congrFun ((lead_of_form T g hu hi).head ⟨i,le_rfl⟩) l
      rw [piece_apply,ite_eq_left h₂] at h₃
      exact congrArg (· * monomials S n T.d (-y) (-T.c) x g l j) h₃
    · have h₂ := h₁.trans_eq (congrArg T.priority h.symm)
      rw [T.later g u hu i hi l h₂,mono_other g i l (ne_of_apply_ne T.priority h₂.ne)]
  · rw [mono_other g l j h,mul_zero,mul_zero]

end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.invert_head
#print axioms Global366.SlotEnergy.Component.read_active
