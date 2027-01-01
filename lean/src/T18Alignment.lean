import T18Support

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

variable (D : Data p E ι m)

def slots (u : ℝ) (x : aligned D u) : Layer.Slot p E := (x.val.1,D.g x.val.2)
def rows (u : ℝ) (x : aligned D u) : Fin m → E := D.b x.val.2
def orders (u : ℝ) (x : aligned D u) : ℕ := D.q x.val.2

omit [NumberField E] in
theorem free_aligned (u : ℝ) : Independent (slots D u) (rows D u) := by
  intro x
  let t := (p.val:ℝ)^x.val.1 * u
  let v := D.g x.val.2
  have ht : 0 < t := by
    obtain ⟨l,h,hl,hb⟩ := D.support
    exact hl.trans_le (hb x.val.2 x.property).1
  let J := {y // slots D u y = slots D u x}
  have same (y : J) : y.val.val.1 = x.val.1 :=
    by have e := congrArg Prod.fst (show slots D u y.val = slots D u x from y.property); exact e
  let f : J → {i // t ∈ D.active i ∧ D.g i = v} :=
    fun y => ⟨y.val.val.2,by unfold t; rw [← same y]; exact y.val.property,
      congrArg Prod.snd (show slots D u y.val = slots D u x from y.property)⟩
  refine (D.free t ht v).comp f ?_
  intro y z h
  exact Subtype.ext (Subtype.ext (Prod.ext ((same y).trans (same z).symm)
    (show (f y).val = (f z).val from congrArg Subtype.val h)))

omit [NumberField E] in
theorem shift_active (u : ℝ) (s : ℤ) (i : ι) :
    (s,i) ∈ aligned D (p.val*u) ↔ (s+1,i) ∈ aligned D u := by
  have h : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  change (p.val:ℝ)^s * (p.val*u) ∈ D.active i ↔ (p.val:ℝ)^(s+1) * u ∈ D.active i
  rw [zpow_add₀ h,zpow_one,mul_assoc]

def matchRows (u : ℝ) : aligned D (p.val*u) ≃ aligned D u where
  toFun x := ⟨(x.val.1+1,x.val.2),(shift_active D u _ _).mp x.property⟩
  invFun x := ⟨(x.val.1-1,x.val.2),(shift_active D u _ _).mpr (by rw [sub_add_cancel]; exact x.property)⟩
  left_inv x := Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)
  right_inv x := Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)

omit [NumberField E] in
theorem match_slots (u : ℝ) :
    slots D (p.val*u) = down (slots D u) ∘ matchRows D u := by
  funext x
  exact Prod.ext (add_sub_cancel_right _ _).symm rfl

variable [Fintype ι] (F : Coordinates p E m)

def alignedBlock (u : ℝ) : Split.Block p E :=
  ⟨aligned D u,(aligned_finite D u).fintype,m,slots D u,orders D u,F,rows D u,free_aligned D u⟩

variable [IsGalois ℚ E] (w : Fin m → ℝ)

def cost (u : ℝ) : ℝ := Split.localValue (alignedBlock D F u) w u

theorem cost_step (hF : OverBase F) (u : ℝ) :
    cost D F w (p.val*u) = (p.val:ℝ) * cost D F w u := by
  let := (aligned_finite D u).fintype
  let := (aligned_finite D (p.val*u)).fintype
  let e := matchRows D u
  have h := signed_step_cost (slots D u) (orders D u) F (rows D u) (free_aligned D u) (fun j => u*w j)
  rw [basis_fixed F hF] at h
  have he := signed_reindex e (down (slots D u)) (orders D u) F (rows D u)
    (independent_down _ _ (free_aligned D u)) (fun j => (p.val:ℝ)*(u*w j))
  rw [← match_slots D u] at he
  have he' : (fun j => (p.val:ℝ)*u*w j) = fun j => (p.val:ℝ)*(u*w j) :=
    funext fun j => mul_assoc _ _ _
  rw [← he'] at he h
  exact he.trans h

end
end Erdos366.Transport
