import T18Source

namespace Erdos366.Embedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag Erdos366.Transport
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

structure Motion (p : Nat.Primes) where
  σ : ℂ_[p] ≃+* ℂ_[p]
  iso : ∀ z, ‖σ z‖ = ‖z‖

variable (g : Motion p)

def disk : OC p ≃+* OC p where
  toFun x := ⟨g.σ x, (g.iso x).trans_le x.property⟩
  invFun x := ⟨g.σ.symm x, by
    change ‖g.σ.symm x‖ ≤ 1
    rw [← g.iso, RingEquiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext (g.σ.symm_apply_apply _)
  right_inv x := Subtype.ext (g.σ.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add g.σ _ _)
  map_mul' x y := Subtype.ext (map_mul g.σ _ _)

theorem disk_norm (z : OC p) : ‖(disk g z : ℂ_[p])‖ = ‖(z : ℂ_[p])‖ := g.iso _

abbrev pIdeal (p : Nat.Primes) : Ideal (OC p) := Ideal.span {(p.val : OC p)}

def residue : (OC p ⧸ pIdeal p) ≃+* (OC p ⧸ pIdeal p) :=
  Ideal.quotientEquiv _ _ (disk g) (by simp [pIdeal, Ideal.map_span])

def tiltAut : Tilt p ≃+* Tilt p :=
  { Perfection.map p.val (residue g).toRingHom with
    invFun := Perfection.map p.val (residue g).symm.toRingHom
    left_inv := fun x => Perfection.ext fun i =>
      (residue g).symm_apply_apply (PreTilt.coeff i x)
    right_inv := fun x => Perfection.ext fun i =>
      (residue g).apply_symm_apply (PreTilt.coeff i x) }

open Perfection

theorem untilt_aut (u : Tilt p) : (tiltAut g u).untilt = disk g u.untilt := by
  let q := quotientMulEquiv p.val (pIdeal p)
  let v := q.symm u
  let w := mapMonoidHom p.val (disk g).toMonoidHom v
  have he : q w = tiltAut g u := by
    rw [show u = q v from (q.apply_symm_apply u).symm]
    apply Perfection.ext
    intro i
    exact Ideal.quotientEquiv_mk (pIdeal p) (pIdeal p) (disk g)
      (by simp [pIdeal, Ideal.map_span]) (coeffMonoidHom (OC p) p.val i v) |>.symm
  have eq (z : Tilt p) : coeffMonoidHom (OC p) p.val 0 (q.symm z) = z.untilt :=
    coeff_zero_symm_quotientMulEquiv z
  rw [← eq,← he,q.symm_apply_apply,← eq u]
  rfl

theorem nu_aut (u : Tilt p) : nu p (tiltAut g u) = nu p u := by
  rw [nu,nu,untilt_aut,disk_norm]

end
end Erdos366.Embedding
