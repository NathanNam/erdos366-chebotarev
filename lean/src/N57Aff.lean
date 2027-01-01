import N57Base
import Q58Cascade
namespace Erdos366.Noise
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {f g : ℂ → ℂ}

theorem aff_const (a : ℂ) : Aff (fun _ => a) :=
  ⟨a,0,0,by simp⟩

theorem aff_identity : Aff (fun z => z) :=
  ⟨0,1,0,by simp⟩

theorem aff_add (hf : Aff f) (hg : Aff g) : Aff (fun z => f z + g z) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨d,e,k,l⟩ := hg
  refine ⟨a+d,b+e,c+k,fun z => ?_⟩
  dsimp only
  rw [h,l]
  ring

theorem aff_scale (u : ℂ) (hf : Aff f) : Aff (fun z => u * f z) := by
  obtain ⟨a,b,c,h⟩ := hf
  refine ⟨u*a,u*b,u*c,fun z => ?_⟩
  dsimp only
  rw [h]
  ring

theorem aff_star (hf : Aff f) : Aff (fun z => star (f z)) := by
  obtain ⟨a,b,c,h⟩ := hf
  refine ⟨star a,star c,star b,fun z => ?_⟩
  dsimp only
  rw [h,star_add,star_add,star_mul,star_mul,star_star]
  ring

theorem quad_const (a : ℂ) : Quad (fun _ => a) := by
  simpa only [mul_one] using Quad.prod (aff_const a) (aff_const 1)

theorem quad_sub (hf : Quad f) (hg : Quad g) : Quad (fun z => f z - g z) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using Quad.add hf (Quad.scale (-1) hg)

theorem aff_sum {n : Type} (s : Finset n) (v : ℂ → n → ℂ)
    (hv : ∀ j, Aff (fun z => v z j)) : Aff (fun z => ∑ j ∈ s, v z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aff_const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact aff_add (hv a) ih

theorem quad_sum {n : Type} (s : Finset n) (v : ℂ → n → ℂ)
    (hv : ∀ j, Quad (fun z => v z j)) : Quad (fun z => ∑ j ∈ s, v z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using quad_const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Quad.add (hv a) ih

end
end Erdos366.Noise
