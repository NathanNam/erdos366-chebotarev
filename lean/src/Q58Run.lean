import Q58Analytic
namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n : Type} [Fintype n] [DecidableEq n]
variable {C X T U A B Y : Matrix n n ℂ}

open scoped MatrixOrder ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}

/-- A node and the rotation applied just before that node.
The center h and the factors are fixed while the parameter varies. -/
structure Node (E n : Type) [Fintype n] [DecidableEq n] where
  rot : E → Matrix n n ℂ
  C : Matrix n n ℂ
  T : Matrix n n ℂ
  h : n → ℂ
  symm : C.IsSymm
  strict : ‖C‖ < 1
  factor : Tᴴ * T = 1 - Cᴴ * C

def from_factors (r : E → Matrix n n ℂ) {G K L U : Matrix n n ℂ}
    (gp : G.PosDef) (ks : K.IsSymm) (pd : (G - Kᴴ * (G.map star)⁻¹ * K).PosDef)
    (gu : G = Uᴴ⁻¹ * U⁻¹) (gl : Lᴴ * L = G - Kᴴ * (G.map star)⁻¹ * K)
    (a : n → ℂ) : Node E n :=
  ⟨r, Uᵀ * K * U, L * U, U⁻¹ *ᵥ a, (node_factors gp ks pd gu gl).1,
    (node_factors gp ks pd gu gl).2.1,(node_factors gp ks pd gu gl).2.2⟩

structure Stage (n : Type) where
  X : Matrix n n ℂ
  W : n → ℂ
  gain : ℂ

def turned (R : Matrix n n ℂ) (s : Stage n) : Stage n :=
  ⟨R * s.X * Rᵀ, R *ᵥ s.W, s.gain⟩

def step (d : Node E n) (s : Stage n) : Stage n :=
  ⟨squeeze d.T s.X d.C, moved d.T s.X d.C (shift s.X s.W d.h),
    s.gain + increment d.C s.X s.W d.h⟩

/-- The list order is the order of the nodes in the source.
Recursion processes the tail first. -/
def run (w : n → ℂ) (z : E) : List (Node E n) → Stage n
  | [] => ⟨0,w,0⟩
  | d :: ds => step d (turned (d.rot z) (run w z ds))

def target (w : n → ℂ) (ds : List (Node E n)) (r : E → Matrix n n ℂ) (z : E) : Stage n :=
  turned (r z) (run w z ds)

def Good (s : Stage n) : Prop := s.X.IsSymm ∧ ‖s.X‖ < 1

def Regular (f : E → Stage n) (z : E) : Prop :=
  AnalyticAt ℂ (fun y => (f y).X) z ∧ AnalyticAt ℂ (fun y => (f y).W) z ∧
    AnalyticAt ℂ (fun y => (f y).gain) z

def Admissible (r : E → Matrix n n ℂ) (z : E) : Prop :=
  AnalyticAt ℂ r z ∧ (r z)ᴴ * (r z) ≤ 1

theorem turn_regular {f : E → Stage n} {r : E → Matrix n n ℂ}
    (hs : Good (f z)) (hf : Regular f z) (hr : Admissible r z) :
    Good (turned (r z) (f z)) ∧ Regular (fun y => turned (r y) (f y)) z :=
  ⟨⟨symmetric_product hs.1,rotate_strict hs.2 hr.2⟩,
   ⟨(hr.1.mul hf.1).mul (transpose_at hr.1),action_at hr.1 hf.2.1,hf.2.2⟩⟩

theorem step_regular (d : Node E n) {f : E → Stage n}
    (hs : Good (f z)) (hf : Regular f z) :
    IsUnit (denom (f z).X d.C) ∧
      Good (step d (f z)) ∧ Regular (fun y => step d (f y)) z := by
  obtain ⟨hj,hx,hy,_⟩ := at_node d.symm hs.1 d.strict hs.2 d.factor (f z).W d.h
  obtain ⟨ha,hb,hc⟩ := node_at hf.1 hf.2.1 hj d.T d.h
  exact ⟨hj,⟨hx,hy⟩,ha,hb,hf.2.2.add hc⟩

end
end Erdos366.Change
