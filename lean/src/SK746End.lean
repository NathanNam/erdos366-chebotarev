import SK743End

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


open Matrix Finset Erdos366.Chain Erdos366.Noise Erdos366.Head Erdos366.A6
variable {I D X : Type} [Fintype D] [DecidableEq D] [Fintype X]
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

def charge746 (b : Link I D) (u : X → D → ℂ) :=
  (rmean (fun x => (star (u x) ⬝ᵥ b.G *ᵥ u x).re - (u x ⬝ᵥ b.K *ᵥ u x).re) +
    b.G.trace.re) / 2

theorem cost746 (x : X → ℕ → D → ℂ) (μ : ℕ → D → ℂ) (key : ℕ → D → I)
    (hi : ∀ j, Function.Injective (key j)) (bs : List (Link I D)) :
    ((signals x μ key hi bs).map nodeB).sum =
      ∑ j : Fin bs.length, charge746 (bs.get j) (fun a => x a j.rev.val - μ j.rev.val) := by
  induction bs with
  | nil => simp [signals]
  | cons b bs ih =>
    rw [signals,List.map_cons,List.sum_cons,ih]
    let g (j : Fin (bs.length+1)) := charge746 ((b :: bs).get j)
      (fun a => x a j.rev.val - μ j.rev.val)
    refine Eq.trans ?_ (Fin.sum_univ_succ g).symm
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => ?_)
    · have h₀ : (0 : Fin (bs.length+1)).rev.val = bs.length := by simp
      unfold g
      rw [h₀]
      rfl
    have he : j.succ.rev.val = j.rev.val := by
      simp only [Fin.val_rev,Fin.val_succ]
      omega
    unfold g
    rw [he]
    rfl

section
variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem bound746 (s : Bands ι) (b : Link I ι)
    (hG : b.G.trace.re ≤ s.cap)
    (hq : ∀ z : ℂ, (star (s.x z) ⬝ᵥ b.G *ᵥ s.x z -
      s.x z ⬝ᵥ b.K *ᵥ s.x z).re = s.r * ‖z‖^2)
    (z : X → ℂ) :
    charge746 b (fun x => s.x (z x)) ≤ (s.r * rmean (fun x => ‖z x‖^2) + s.cap)/2 := by
  have he (a : X) := hq (z a)
  simp only [Complex.sub_re] at he
  rw [charge746]
  simp only [he,rmean,← mul_sum]
  rw [mul_left_comm _ s.r]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl hG) (by norm_num)
end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.charge746
#print axioms Erdos366.Skeleton.Neutral.cost746
#print axioms Erdos366.Skeleton.Neutral.bound746
