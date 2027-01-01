import BL78Finish
namespace Erdos366.SupplyGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.GateHeat
open Erdos366.FreshGate (ambient)
variable {B C J : Sector} {R d x s t h z : ℝ} {n : ℕ}

/-- A width d² on either side permits an imbalance of at most d in
either interpolation weight. No division by a sector endpoint gap. -/
theorem weight_error (a : Scale R d) (g : Triple R d x B C J)
    (e : Equilibrium B J C s t) : |s - 1/2| ≤ d := by
  obtain ⟨u,v,w,l,hl,m,hm,r,hr,eq⟩ := e
  obtain ⟨bl,bu⟩ := g.left.tight a
  obtain ⟨cl,cu⟩ := g.right.tight a
  obtain ⟨jl,ju⟩ := g.middle.tight a
  obtain ⟨ll,lu⟩ := Sector.mem_iff.mp hl
  obtain ⟨ml,mu⟩ := Sector.mem_iff.mp hm
  obtain ⟨rl,ru⟩ := Sector.mem_iff.mp hr
  have low := add_le_add (mul_le_mul_of_nonneg_left (bl.trans ll) u)
    (mul_le_mul_of_nonneg_left (cl.trans rl) v)
  have high := add_le_add (mul_le_mul_of_nonneg_left (lu.trans bu) u)
    (mul_le_mul_of_nonneg_left (ru.trans cu) v)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ a.pos <;>
    linarith only [eq,low,high,jl.trans ml,mu.trans ju,
      congrArg (· * x) w,congrArg (· * d) w,congrArg (· * d^2) w]

def tempAt (h z : ℝ) (n i : ℕ) : ℝ := h - (i:ℝ) / n * z

theorem temp_split {i j : ℕ} (p : i < n) (q : j < n) (h z : ℝ) :
    tempAt h z (2*n) (i+j) = (tempAt h z n i + tempAt h z n j)/2 ∧
    |tempAt h z n i - tempAt h z n j| ≤ |z| := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt p
  have hi : (i:ℝ)/n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast p.le)
  have hj : (j:ℝ)/n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast q.le)
  have hd : |(j:ℝ)/n - i/n| ≤ 1 := abs_le.mpr (by
    have ai : 0 ≤ (i:ℝ)/n := by positivity
    have aj : 0 ≤ (j:ℝ)/n := by positivity
    constructor <;> linarith)
  constructor
  · unfold tempAt
    push_cast
    field_simp
    ring
  · rw [show tempAt h z n i - tempAt h z n j = ((j:ℝ)/n - i/n)*z by unfold tempAt; ring,
      abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg z) hd

/-- One step for every equilibrium. Angular loss and already accumulated
child error are charged separately. The slope variable z is signed. -/
theorem one_step {a b c f E : ℝ} (q : Scale R d) (g : Triple R d x B C J)
    (e : Equilibrium B J C s t) (bound : |c-f| ≤ |z|)
    (le : |a-c| ≤ E) (re : |b-f| ≤ E) :
    |s*a+t*b-(c+f)/2| ≤ E + d*|z| := by
  have w := e.2.2.1
  have h₁ : |s*(a-c)+t*(b-f)| ≤ E := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg e.1,abs_of_nonneg e.2.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left le e.1)
      (mul_le_mul_of_nonneg_left re e.2.1)).trans_eq (by rw [← add_mul,w,one_mul])
  have h₂ : |(s-1/2)*(c-f)| ≤ d*|z| := by
    rw [abs_mul]
    exact mul_le_mul (weight_error q g e) bound (abs_nonneg _) q.pos.le
  rw [show s*a+t*b-(c+f)/2 = (s*(a-c)+t*(b-f)) + (s-1/2)*(c-f) by
    linear_combination f * w]
  exact (abs_add_le ..).trans (add_le_add h₁ h₂)

/-- Temperatures of one supported summand. A leaf chooses any in-range
slot. A join adds indices and uses the minimum equilibrium temperature. -/
def Term (h z : ℝ) : {J : Sector} → {n : ℕ} → Layout ambient J n → ℕ → ℝ → Prop
  | _,_,.leaf _ m _,i,a => i < m ∧ a = tempAt h z m i
  | _,_,@Layout.fork _ B C _ J _ _ l r,k,a =>
    ∃ i j u v, Term h z l i u ∧ Term h z r j v ∧ k = i+j ∧ a = heat B J C u v

theorem along_path (q : Scale R d) (l : Layout ambient J n)
    (p : Facing d (pivot J) J) (e : |pivot J| + space d (plan l) ≤ R*d)
    (a : Directed d l) {i : ℕ} {v : ℝ} (r : Term h z l i v) :
    i < n ∧ |v-tempAt h z n i| ≤ (depth (plan l):ℝ) * (d*|z|) := by
  induction l generalizing i v with
  | leaf =>
    obtain ⟨lt,eq⟩ := r
    exact ⟨lt, by rw [eq]; simp [plan,depth]⟩
  | @fork B C m J j g l w L W =>
    obtain ⟨i,k,x,y,f,b,rfl,rfl⟩ := r
    obtain ⟨t,⟨pl,el⟩,pw,ew⟩ := descend q p (plan l) (plan w) e a.1 a.2.1
    obtain ⟨hi,le⟩ := L pl el a.2.2.1 f
    obtain ⟨hk,re⟩ := W pw ew a.2.2.2 b
    obtain ⟨eq,small⟩ := temp_split hi hk h z
    obtain ⟨s,u,em,hm⟩ := (heat_min (B := B) (J := J) (C := C)
      (Or.inl ⟨g.1,g.2.1⟩) x y).1
    let M := max (depth (plan l)) (depth (plan w))
    have al : (depth (plan l):ℝ) ≤ (M:ℝ) := by exact_mod_cast le_max_left _ _
    have ar : (depth (plan w):ℝ) ≤ (M:ℝ) := by exact_mod_cast le_max_right _ _
    have pos : 0 ≤ d*|z| := mul_nonneg q.pos.le (abs_nonneg z)
    refine ⟨by omega,?_⟩
    rw [eq,← hm]
    change _ ≤ ((M+1:ℕ):ℝ) * _
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact one_step q t em small (le.trans (mul_le_mul_of_nonneg_right al pos))
      (re.trans (mul_le_mul_of_nonneg_right ar pos))

/-- A common shift pays for every such scalar interpolation, for both
signs of the gradient. No assertion about the price of imposing it. -/
theorem raised (l : Layout ambient J n)
    (hd : 0 < d) (ht : d ≤ threshold (depth (plan l)))
    (r : J = Erdos366.FreshGate.strip 0 (halfWidth d) (by unfold halfWidth; positivity))
    (a : Directed d l) {i : ℕ} {v : ℝ}
    (b : Term (h + depth (plan l) * (d*|z|)) z l i v)
    : tempAt h z n i ≤ v := by
  have q := scales (depth (plan l)) hd ht
  have p : Facing d (pivot J) J ∧ pivot J = 0 := by
    rw [r]
    exact ⟨(start q).1,(start q).2.1⟩
  have room : |pivot J| + space d (plan l) ≤ reach (depth (plan l))*d := by
    rw [p.2,abs_zero]
    unfold space reach
    linarith
  have f := (abs_le.mp (along_path q l p.1 room a b).2).1
  unfold tempAt at f ⊢
  linarith

end
end Erdos366.SupplyGate
