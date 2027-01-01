import FlagLift

/-! From a common priority and its graded images to the actual ordered
row system. There is one symmetric block, with arbitrary scalar blocks
before or after it. The priority is fixed across all slots. -/
namespace Global366.SlotEnergy.Component
open SymStep GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {K P S : Type} [Field K] [NumberField K] [Fintype P] [Fintype S]
  {n : ℕ} {x y c d : K} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}

def monomials (S : Type) (n : ℕ) (x y c d : K) (g : Aut K) :
    Matrix (Coord n S) (Coord n S) K :=
  Matrix.fromBlocks (powerMatrix n (g.symm x) (g.symm y) (g.symm c) (g.symm d))
    0 0 1

theorem mono_independent (S : Type) [Fintype S] (n : ℕ) (hd : x*d-y*c=1) (g : Aut K) :
    LinearIndependent K (monomials S n x y c d g).row := by
  have he : g.symm x * g.symm d - g.symm y * g.symm c = 1 := by
    rw [← map_mul,← map_mul,← map_sub,hd,map_one]
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  change (monomials S n x y c d g).det ≠ 0
  unfold monomials
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,powerMatrix_det,he,one_pow,one_mul]
  exact one_ne_zero

abbrev priorities (n : ℕ) (r : Option S → ℕ) : Coord n S → ℕ := fun i => r (block i)

structure Plan (x y : K) (n : ℕ) (q : P → Profile (Aut K)) (f : S → Profile (Aut K)) where
  old : P → Coord n S → K
  r : Option S → ℕ
  unique : Function.Injective r
  c : K
  d : K
  det : x*d-y*c = 1
  free : ∀ g u, 0 < u → ∀ k, 0 < k → LinearIndependent K (atLevel (fun j => q j g u) old k)
  grades : ∀ g u, 0 < u →
    Adapted (priorities n r) old (fun j => q j g u) (monomials S n x y c d g).row
      (finalOrders f n g u)

namespace Plan
variable (D : Plan x y n q f)

def last (g : Aut K) (u : ℝ) :=
  lifts (priorities n D.r) D.old (fun j => q j g u)
    (monomials S n x y D.c D.d g).row (finalOrders f n g u)

def rows : RowSystem K P S n q f :=
  of_levels D.old D.last (by
    intro g u hu k hk
    have hh := lift_flag (D.grades g u hu) (mono_independent S n D.det g) hk
    exact ⟨D.free g u hu k hk,hh.1,hh.2.symm⟩)

theorem on_block (g : Aut K) (u : ℝ) (hu : 0 < u) (i j : Coord n S)
    (hi : 0 < finalOrders f n g u i) (he : block j = block i) :
    D.rows.finalRows g u i j = monomials S n x y D.c D.d g i j := by
  have h := congrFun (lifts_spec (D.grades g u hu) i hi).2 j
  rw [piece_apply,ite_eq_left (congrArg D.r he)] at h
  exact h

def form : Triangular D.rows x y where
  priority := D.r
  unique := D.unique
  c := D.c
  d := D.d
  unimodular := D.det
  later g u hu i hi j hj := (lifts_spec (D.grades g u hu) i hi).1.2 j hj
  scalar g u hu s hs := by
    rw [D.on_block g u hu (.inr s) (.inr s) hs rfl]
    simp [monomials]
  leading g u hu i hi j := D.on_block g u hu (.inl i) (.inl j) hi rfl

end Plan
end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.mono_independent
#print axioms Global366.SlotEnergy.Component.Plan.rows
#print axioms Global366.SlotEnergy.Component.Plan.form
