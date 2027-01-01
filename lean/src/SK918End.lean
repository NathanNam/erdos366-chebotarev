import SK916End
import SK917End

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


open Finset Matrix Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
variable {I A C D P X : Type} [Fintype X]

def feasible918 {D : Type} [Fintype D] [DecidableEq D]
    (e : D → I) (l g p q : D → ℝ) (x : X → D → ℂ) (r : ℝ) : Prop :=
  ∃ w : Link I D, w.e = e ∧ w.l = g ∧
    (∀ i, 0 < (w.L i i).re ∧ ((w.L i i).re : ℂ) = w.L i i) ∧
    (∀ i, 0 < (w.U i i).re ∧ ((w.U i i).re : ℂ) = w.U i i) ∧
    (∀ t j, w.L t j ≠ 0 → l j ≤ l t) ∧
    tax807 p q w + charge746 w x ≤ r

variable [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C]
    (e : P → I) (l g p q : P → ℝ) (x : X → P → ℂ)

theorem sigma918 {F : C → Type} [∀ c, Fintype (F c)] [∀ c, DecidableEq (F c)]
    (σ : (Σ c, F c) ≃ P) (hg : Function.Injective g) (r : C → ℝ)
    (h : ∀ c, feasible918 (fun j => e (σ ⟨c,j⟩)) (fun j => l (σ ⟨c,j⟩))
      (fun j => g (σ ⟨c,j⟩)) (fun j => p (σ ⟨c,j⟩)) (fun j => q (σ ⟨c,j⟩))
      (fun a j => x a (σ ⟨c,j⟩)) (r c)) :
    feasible918 e l g p q x (∑ c, r c) := by
  unfold feasible918 at h
  choose b he hb hL hU hl hc using h
  obtain ⟨w,we,wg,wL,wU,wl,hh⟩ := physical850 (X:=X) b σ e l g p q hg
    (fun c => congrFun (he c)) (fun c => congrFun (hb c)) hL hU hl
  exact ⟨w,we,wg,wL,wU,wl,(hh x).le.trans (sum_le_sum fun i _ => hc i)⟩

def split918 (A C D : Type) : (Σ i : Option C, i.elim A (fun _ => D)) ≃ A ⊕ (C × D) where
  toFun
    | ⟨none,a⟩ => .inl a
    | ⟨some i,j⟩ => .inr (i,j)
  invFun
    | .inl a => ⟨none,a⟩
    | .inr z => ⟨some z.1,z.2⟩
  left_inv z := by rcases z with ⟨_|i,j⟩ <;> rfl
  right_inv z := by cases z <;> rfl

variable [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
theorem physical918 (σ : A ⊕ (C × D) ≃ P) (hg : Function.Injective g) (r₀ : ℝ) (r : C → ℝ)
    (h₀ : feasible918 (fun j => e (σ (.inl j))) (fun j => l (σ (.inl j)))
      (fun j => g (σ (.inl j))) (fun j => p (σ (.inl j))) (fun j => q (σ (.inl j)))
      (fun a j => x a (σ (.inl j))) r₀)
    (h : ∀ c, feasible918 (fun j => e (σ (.inr (c,j)))) (fun j => l (σ (.inr (c,j))))
      (fun j => g (σ (.inr (c,j)))) (fun j => p (σ (.inr (c,j)))) (fun j => q (σ (.inr (c,j))))
      (fun a j => x a (σ (.inr (c,j)))) (r c)) :
    feasible918 e l g p q x (r₀ + ∑ c, r c) := by
  let hF : ∀ i : Option C, Fintype (i.elim A (fun _ => D)) := by
    intro i
    cases i
    · exact inferInstanceAs (Fintype A)
    exact inferInstanceAs (Fintype D)
  let hE : ∀ i : Option C, DecidableEq (i.elim A (fun _ => D)) := by
    intro i
    cases i
    · exact inferInstanceAs (DecidableEq A)
    exact inferInstanceAs (DecidableEq D)
  let t := fun i : Option C => i.elim r₀ r
  rw [show r₀ + ∑ c, r c = ∑ i, t i by rw [Fintype.sum_option]; rfl]
  apply sigma918 (F:=fun i : Option C => i.elim A (fun _ => D)) e l g p q x ((split918 A C D).trans σ) hg t
  rintro (_|c)
  · exact h₀
  exact h c

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.feasible918
#print axioms Erdos366.Skeleton.Neutral.sigma918
#print axioms Erdos366.Skeleton.Neutral.split918
#print axioms Erdos366.Skeleton.Neutral.physical918
