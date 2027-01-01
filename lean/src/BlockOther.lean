import ChainEnd
import Mathlib.LinearAlgebra.Basis.Prod

/-! At another class, a level may be an arbitrary subspace.
Use the same ambient shear at every level. In an increase the first
factor is V and in a decrease it is W. Exchange the factors as needed
for the source ordering. -/
namespace Global366.SlotEnergy.Component.SymBlock.Other
open Matrix Volume Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {K V W I J : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (f : W →ₗ[K] V)
  (A : Submodule K V) (B : Submodule K W)

def step (z : V × W) := (z.1 + f z.2, z.2)

def respects : Prop := ∀ w ∈ B, f w ∈ A

theorem outside (h : B = ⊥ ∨ A = ⊤) : respects f A B := by
  intro w hw
  rcases h with h | h
  · rw [h,Submodule.mem_bot] at hw
    rw [hw,map_zero]
    exact A.zero_mem
  · rw [h]
    exact Submodule.mem_top

theorem image_iff :
    step f '' (↑(A.prod B) : Set (V × W)) = ↑(A.prod B) ↔ respects f A B := by
  constructor
  · intro he w hw
    have hx : step f (0,w) ∈ A.prod B := by
      change _ ∈ (↑(A.prod B) : Set (V × W))
      rw [← he]
      exact ⟨(0,w),⟨A.zero_mem,hw⟩,rfl⟩
    have hz : (0:V) + f w ∈ A := hx.1
    rwa [zero_add] at hz
  · intro h
    ext z
    constructor
    · rintro ⟨⟨v,w⟩,hv,rfl⟩
      exact ⟨A.add_mem hv.1 (h _ hv.2),hv.2⟩
    · obtain ⟨v,w⟩ := z
      intro hz
      exact ⟨(v - f w,w),⟨A.sub_mem hz.1 (h _ hz.2),hz.2⟩,by simp [step]⟩

variable (h : respects f A B)

def induced : B →ₗ[K] A :=
  (f.comp B.subtype).codRestrict A (fun w => h w.val w.property)

def action (z : A × B) := (z.1 + induced f A B h z.2, z.2)

theorem restrict_step (z : A × B) :
    ((action f A B h z).1.val,(action f A B h z).2.val) =
      step f (z.1.val,z.2.val) := rfl

variable [Fintype I] [Fintype J] (a : Basis I K A) (b : Basis J K B)

def coords : Matrix (I ⊕ J) (I ⊕ J) K :=
  Matrix.of fun i j => (a.prod b).repr (action f A B h ((a.prod b) i)) j

theorem volume (σ : K →+* ℂ) : Built ((coords f A B h a b).map σ) := by
  let C : Matrix J I ℂ := Matrix.of fun i j => σ (a.repr (induced f A B h (b i)) j)
  have he : (coords f A B h a b).map σ = Matrix.fromBlocks 1 0 C 1 := by
    ext i j
    cases i <;> cases j <;>
      simp [coords,C,action,Finsupp.single_apply,Matrix.one_apply,apply_ite σ]
  rw [he]
  exact Built.shear C

end
end Global366.SlotEnergy.Component.SymBlock.Other
open Global366.SlotEnergy.Component.SymBlock.Other
#print axioms outside
#print axioms image_iff
#print axioms restrict_step
#print axioms volume
