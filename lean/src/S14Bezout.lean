import S14Lift

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Jets NumberField
open scoped TensorProduct
variable {p : Nat.Primes} {F : Fontaine p} {E : Type} [Field E] [NumberField E]
variable {s t : ℤ} {d : ℕ}

variable [IsGalois ℚ E] (g h : Fontaine.Branch p E)

theorem witness (ht : t = s+d) (b : 𝓞 E) :
    ‖(g b)^(p.val^d) - h b‖ ≤ ‖(actual t h).e (actual s g).ξ‖ := by
  let A := prism p
  obtain ⟨u,hu,he⟩ := lift_value A s (g b) (Fontaine.branch_norm g b)
  let z : A.R E := algebraMap A.A (A.R E) u - (1 : A.A) ⊗ₜ[ℤ] b
  have hz (r : ℤ) (k : Fontaine.Branch p E) :
      (actual r k).e z = evalA A r u - k b := by
    change slotEv A r k (_ - _) = _
    rw [map_sub,slotEv_incl,slotEv_tmul,map_one,map_one,one_mul]
    rfl
  have hd : (actual s g).ξ ∣ z :=
    ((actual s g).ker _).mp (by rw [hz,he,sub_self])
  have hle := bound_of_dvd (actual t h) hd
  rw [hz,evaluation_power hu ht,he] at hle
  exact hle

theorem coprime_of_norm (s t : ℤ) (h1 : ‖(actual t h).e (actual s g).ξ‖ = 1) :
    IsCoprime (slotXi (prism p) s g) (slotXi (prism p) t h) := by
  let A := actual s g
  let B := actual t h
  let ι := algebraMap (prism p).A ((prism p).R E)
  obtain ⟨u,_,he⟩ := lift_value (prism p) t (B.e A.ξ)⁻¹
    (by rw [norm_inv,show ‖B.e A.ξ‖ = 1 from h1,inv_one])
  have hu : B.e (ι u) = (B.e A.ξ)⁻¹ := (B.incl u).trans he
  have hn : B.e A.ξ ≠ 0 := norm_pos_iff.mp (by rw [show ‖B.e A.ξ‖ = 1 from h1]; exact one_pos)
  obtain ⟨v,hv⟩ := (B.ker (1-ι u * A.ξ)).mp (by
    rw [map_sub,map_one,map_mul,hu,inv_mul_cancel₀ hn,sub_self])
  refine ⟨ι u,v,?_⟩
  change ι u * A.ξ + v * B.ξ = 1
  rw [mul_comm v,← hv,add_sub_cancel]

end
end Erdos366.Sep
