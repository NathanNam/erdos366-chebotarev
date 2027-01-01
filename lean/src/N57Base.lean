import Mathlib.Analysis.CStarAlgebra.Matrix
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def mean {α : Type} [Fintype α] (f : α → ℂ) : ℂ :=
  (Fintype.card α : ℂ)⁻¹ * ∑ a, f a

structure Moments {α : Type} [Fintype α] (v : α → ℂ) (δ : ℝ) : Prop where
  unit : ∀ a, ‖v a‖ = 1
  first : mean v = (δ : ℂ)
  second : mean (fun a => v a * v a) = (δ : ℂ)

def Aff (f : ℂ → ℂ) : Prop :=
  ∃ a b c : ℂ, ∀ z : ℂ, f z = a + b * z + c * star z

inductive Quad : (ℂ → ℂ) → Prop
  | prod {f g : ℂ → ℂ} (hf : Aff f) (hg : Aff g) : Quad (fun z => f z * g z)
  | add {f g : ℂ → ℂ} (hf : Quad f) (hg : Quad g) : Quad (fun z => f z + g z)
  | scale (c : ℂ) {f : ℂ → ℂ} (hf : Quad f) : Quad (fun z => c * f z)
  | conj {f : ℂ → ℂ} (hf : Quad f) : Quad (fun z => star (f z))

def Separate {ι : Type} [DecidableEq ι] (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ (i : ι) (x : ι → ℂ), Quad (fun z => f (Function.update x i z))

end
end Erdos366.Noise
