import SK1097End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Gauss Finset Real
set_option maxHeartbeats 920000

variable {A B K : Type} [Field K] [Field B] [Finite A]
    {D : A → Type} [∀ a, Finite (D a)] (N : A → ℕ)
    {J P : Type} [Finite J] [Finite P] (Q : Arena K B)
    (freq : ∀ a, ℕ → D a → ℝ) (t : A → ℝ) (S b ε : ℝ)
    (y : J → ℝ) (f : P → ℝ)

def roots1098 (a : A) (i : D a) : Fin (N a+1) → B :=
  let r := Q.x (common1076 (N:=N) freq t S b ε y f)
  Fin.cases (r (place1076 a (.inl i))) (fun k => r (place1076 a (.inr (k,i))))

theorem scores1098 {p : PriceAt B} (hQ : Q.Generic p)
    (hb : 0 < b) (hS : 0 ≤ S) (a : A) (i : D a)
    (hl : ∀ k : Fin (N a), 0 ≤ freq a (k.val+1) i) :
    let v := roots1098 N Q freq t S b ε y f a i
    p.av (v 0) = exp (-((S^2-t a)*freq a 0 i/b)) ∧
    ∀ k : Fin (N a), p.av (v k.succ) ≤ 1 := by
  intro v
  have h := hQ.av_x (common1076 (N:=N) freq t S b ε y f)
  refine ⟨h (place1076 a (.inl i)),fun k => ?_⟩
  have he : p.av (v k.succ) = exp (-(S*freq a (k.val+1) i/b)) := by
    simp only [v,roots1098,Fin.cases_succ]
    exact h (place1076 a (.inr (k,i)))
  rw [he]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg hS (hl k)) hb.le))

theorem same1098 (a : A) (i : D a) :
    roots1098 N Q freq t S b ε y f a i = roots1098 N Q freq t S b 0 y f a i := by
  funext k
  cases k using Fin.cases with
  | zero => rfl
  | succ k => simp only [roots1098,Fin.cases_succ]; rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.roots1098
#print axioms Erdos366.Skeleton.Neutral.scores1098
#print axioms Erdos366.Skeleton.Neutral.same1098
