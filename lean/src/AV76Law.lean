import AV76Code


namespace Erdos366.Literal
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {ι : Type} {r : ℕ}

theorem kernel_multiple {x : Vec ι} (h : encode ι r x = 0) :
    ∃ u : Vec ι, x = modulus r • u := by
  have e : ∀ i, (modulus r : ℤ) ∣ x i := fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
  choose u hu using e
  refine ⟨u,?_⟩
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul,hu]

theorem multiple_zero (v : Digits ι r) : modulus r • v = 0 := by
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rfl

theorem respect (f : Vec ι →+ Vec ι) {x y : Vec ι} (h : encode ι r x = encode ι r y) :
    encode ι r (f x) = encode ι r (f y) := by
  obtain ⟨u,hu⟩ := kernel_multiple (r := r) (x := x-y) (by rw [map_sub,h,sub_self])
  apply sub_eq_zero.mp
  rw [← map_sub,← map_sub,hu,map_nsmul,map_nsmul,multiple_zero]

theorem congruent (F : Law ι) {x y x' y' : Vec ι}
    (hx : encode ι r x = encode ι r x') (hy : encode ι r y = encode ι r y') :
    encode ι r (F x y) = encode ι r (F x' y') :=
  (respect (F.flip y) hx).trans (respect (F x') hy)

def descend (r : ℕ) (F : Law ι) : Digits ι r →+ Digits ι r →+ Digits ι r :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => encode ι r (F (decode x) (decode y))) (by
      intro y z
      have h : encode ι r (decode (y+z)) = encode ι r (decode y + decode z) := by
        rw [map_add,section_right,section_right,section_right]
      rw [respect (F (decode x)) h,map_add,map_add]))
    (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      change encode ι r (F (decode (x+y)) (decode z)) =
        encode ι r (F (decode x) (decode z)) + encode ι r (F (decode y) (decode z))
      have h : encode ι r (decode (x+y)) = encode ι r (decode x + decode y) := by
        rw [map_add,section_right,section_right,section_right]
      rw [congruent F h (y := decode z) (y' := decode z) rfl,map_add,
        AddMonoidHom.add_apply,map_add])

theorem descend_encode (F : Law ι) (x y : Vec ι) :
    descend r F (encode ι r x) (encode ι r y) = encode ι r (F x y) :=
  congruent F (section_right _) (section_right _)

def reduction (α ι : Type) (r : ℕ) : ∀ _ : α, Vec ι →+ Digits ι r := fun _ => encode ι r

def rules {δ : Type} (α : Type) (F : δ → Law ι) (r : ℕ) :
    δ → ∀ _ : α, Digits ι r →+ Digits ι r →+ Digits ι r :=
  fun m _ => descend r (F m)

theorem compatible {δ : Type} (α : Type) (F : δ → Law ι) (r : ℕ) :
    Compatible F (reduction α ι r) (rules α F r) :=
  fun m _ x y => descend_encode (F m) x y

end
end Erdos366.Literal
