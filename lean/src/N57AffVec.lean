import N57Aff
namespace Erdos366.Noise
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n : Type} {u v : ℂ → n → ℂ}

def AffineVec (u : ℂ → n → ℂ) : Prop := ∀ j, Aff (fun z => u z j)

theorem affinevec_const (c : n → ℂ) : AffineVec (fun _ => c) :=
  fun j => aff_const (c j)

theorem affinevec_add (hu : AffineVec u) (hv : AffineVec v) :
    AffineVec (fun z => u z + v z) :=
  fun j => aff_add (hu j) (hv j)

theorem affinevec_star (hu : AffineVec u) : AffineVec (fun z => star (u z)) :=
  fun j => aff_star (hu j)

theorem affinevec_noise {ι : Type} [DecidableEq ι] (k : n → ι) (x : ι → ℂ) (i : ι) :
    AffineVec (fun z => Function.update x i z ∘ k) := by
  intro j
  by_cases h : k j = i
  · simpa only [Function.comp_apply,h,Function.update_self] using aff_identity
  · simpa only [Function.comp_apply,Function.update_of_ne h] using aff_const (x (k j))

variable [Fintype n]

theorem affinevec_action (A : Matrix n n ℂ) (hu : AffineVec u) :
    AffineVec (fun z => A *ᵥ u z) := by
  intro i
  exact aff_sum Finset.univ (fun z j => A i j * u z j) (fun j => aff_scale (A i j) (hu j))

theorem quad_pair (hu : AffineVec u) (hv : AffineVec v) : Quad (fun z => u z ⬝ᵥ v z) :=
  quad_sum Finset.univ (fun z j => u z j * v z j) (fun j => Quad.prod (hu j) (hv j))

theorem affinevec_shift (X : Matrix n n ℂ) (hu : AffineVec u) (hv : AffineVec v) :
    AffineVec (fun z => shift X (u z) (v z)) :=
  affinevec_add (affinevec_add hu hv) (affinevec_action X (affinevec_star hv))

theorem quad_increment [DecidableEq n] (C X : Matrix n n ℂ) (hu : AffineVec u) (hv : AffineVec v) :
    Quad (fun z => increment C X (u z) (v z)) := by
  have hs := affinevec_shift X hu hv
  exact quad_sub
    (quad_pair (affinevec_star hv) (affinevec_shift X (affinevec_add hu hu) hv))
    (quad_pair hs (affinevec_action (C * (denom X C)⁻¹) hs))

end
end Erdos366.Noise
