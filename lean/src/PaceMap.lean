import ExteriorSharp

/-! A single inclusion and projection attached to a chosen basis.
The maps are fixed before choosing the frequency or cut. -/
namespace Global366.SlotEnergy.Component.Interlace
open Module Exterior Submodule
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {K I V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {s : I → Prop}
  (v : Basis I K V) (w : Basis {i // s i} K W)

def inc : W →ₗ[K] V := w.constr K (fun j => v j.val)

def proj : V →ₗ[K] W :=
  v.constr K (fun i => if h : s i then w ⟨i,h⟩ else 0)

theorem inc_at (j : {i // s i}) : inc v w (w j) = v j.val := by
  simp [inc]

theorem proj_at (j : {i // s i}) : proj v w (v j.val) = w j := by
  simp [proj,j.property]

theorem proj_off (i : I) (h : ¬s i) : proj v w (v i) = 0 := by
  simp [proj,h]

theorem inc_coord (j : {i // s i}) (y : W) :
    v.repr (inc v w y) j.val = w.repr y j := by
  have hh : (v.coord j.val).comp (inc v w) = w.coord j := by
    apply w.ext
    intro k
    by_cases he : k = j
    · subst k
      simp [inc_at,Basis.coord_apply]
    · have h : k.val ≠ j.val := fun a => he (Subtype.ext a)
      simp [inc_at,Basis.coord_apply,h,he]
  exact LinearMap.congr_fun hh y

theorem proj_coord (j : {i // s i}) (x : V) :
    w.repr (proj v w x) j = v.repr x j.val := by
  have hh : (w.coord j).comp (proj v w) = v.coord j.val := by
    apply v.ext
    intro i
    by_cases h : s i
    · let k : {i // s i} := ⟨i,h⟩
      change w.coord j (proj v w (v k.val)) = v.coord j.val (v k.val)
      rw [proj_at]
      by_cases he : k = j
      · rw [he]
        simp
      · have hd : k.val ≠ j.val := fun a => he (Subtype.ext a)
        simp [Basis.coord_apply,he,hd]
    · have hd : i ≠ j.val := fun he => h (he.symm ▸ j.property)
      simp [Basis.coord_apply,proj_off v w i h,hd]
  exact LinearMap.congr_fun hh x

theorem member (a : I → ℕ) (k : ℕ) (x : V) :
    x ∈ cut v a k ↔ ∀ i, v.repr x i ≠ 0 → k ≤ a i := by
  rw [show cut v a k = span K (v '' {i | k ≤ a i}) from rfl,v.mem_span_image]
  simp [Set.subset_def]

end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms inc_coord
#print axioms proj_coord
#print axioms member
