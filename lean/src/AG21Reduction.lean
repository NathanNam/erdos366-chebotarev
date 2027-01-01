import AF21Portal

namespace Erdos366.BlockFlag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
open Erdos366.Primary Erdos366.Fibres Erdos366.Depth
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {m k r : ℕ}

abbrev Local (p : Nat.Primes) (E : Type) [Field E] := 𝓞 E ⊗[ℤ] ℤ_[p.val]

def reducePadic (p : Nat.Primes) (E : Type) [Field E] (s : ℕ) :
    ℤ_[p.val] →+* ModO E (p.val^s) :=
  (ZMod.castHom (ringChar.dvd (ModO.cast_self _)) _).comp (PadicInt.toZModPow s)

/-- Literal reduction through the tensor factors, without the period ring. -/
def residue (p : Nat.Primes) (E : Type) [Field E] (s : ℕ) :
    Local p E →+* ModO E (p.val^s) :=
  (Algebra.TensorProduct.lift (modO (K := E) (p.val^s)).toIntAlgHom
    (reducePadic p E s).toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom

open Erdos366.Transport

omit [NumberField E] in
theorem paired_lift (p : Nat.Primes) (E : Type) [Field E] (s : ℕ) (x : Local p E) :
    ∃ a : 𝓞 E, modO (p.val^s) a = residue p E s x ∧
      (p.val : (prism p).R E)^s ∣ coeff p E x - (prism p).const E a := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,ha,hc⟩ := hx
    obtain ⟨b,hb,hd⟩ := hy
    refine ⟨a+b,by rw [map_add,map_add,ha,hb],?_⟩
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hc hd
  | tmul a t =>
    let j := (PadicInt.toZModPow s t).val
    have hj : (p.val : ℤ_[p.val])^s ∣ t - j := by
      rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
          map_sub,map_natCast,sub_eq_zero]
      exact (ZMod.natCast_zmod_val _).symm
    let f := ((prism p).incl E).comp (padic p)
    have hf : (p.val : (prism p).R E)^s ∣ f t - j := by
      simpa only [map_sub,map_pow,map_natCast] using map_dvd f hj
    refine ⟨a*(j : 𝓞 E),?_,?_⟩
    · change modO (p.val^s) (a*(j : 𝓞 E)) = modO (p.val^s) a * reducePadic p E s t
      rw [map_mul,map_natCast]
      let c : ZMod (p.val^s) →+* ModO E (p.val^s) :=
        ZMod.castHom (ringChar.dvd (ModO.cast_self _)) _
      change _ = _ * c (PadicInt.toZModPow s t)
      rw [← map_natCast c j,show (j : ZMod (p.val^s)) = _ from ZMod.natCast_zmod_val _]
    · change (p.val : (prism p).R E)^s ∣ (prism p).const E a * f t - (prism p).const E (a*(j : 𝓞 E))
      rw [map_mul,map_natCast,← mul_sub]
      exact dvd_mul_of_dvd_right hf _

end
end Erdos366.BlockFlag
