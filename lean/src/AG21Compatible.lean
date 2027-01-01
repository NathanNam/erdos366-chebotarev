import AG21Reduction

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

open Erdos366.Transport
omit [NumberField E] in
theorem represents_coefficient {s : ℕ} (x : Local p E) (a : 𝓞 E)
    (ha : modO (p.val^s) a = residue p E s x) :
    (p.val : (prism p).R E)^s ∣ coeff p E x - (prism p).const E a := by
  obtain ⟨b,hb,hd⟩ := paired_lift p E s x
  have h0 : modO (p.val^s) (b-a) = 0 := by rw [map_sub,hb,ha,sub_self]
  have h1 := map_dvd ((prism p).const E) (modO_eq_zero.mp h0)
  rw [map_natCast,Nat.cast_pow,map_sub] at h1
  have hh := dvd_add hd h1
  rwa [sub_add_sub_cancel] at hh

omit [NumberField E] in
theorem reduce_padic {s L : ℕ} (h : L ≤ s) (t : ℤ_[p.val]) :
    reduce (pow_dvd_pow p.val h) (reducePadic p E s t) = reducePadic p E L t := by
  let j := (PadicInt.toZModPow s t).val
  have hj : (p.val : ℤ_[p.val])^s ∣ t - j := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
      map_sub,map_natCast,sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  have he (l : ℕ) (hl : l ≤ s) : reducePadic p E l t = j := by
    obtain ⟨a,ha⟩ := dvd_trans (pow_dvd_pow _ hl) hj
    have h0 : (p.val : ModO E (p.val^l))^l = 0 := by rw [← Nat.cast_pow,ModO.cast_self]
    have hm := congrArg (reducePadic p E l) ha
    rw [map_sub,map_mul,map_pow,map_natCast,map_natCast,h0,zero_mul,sub_eq_zero] at hm
    exact hm
  rw [he s le_rfl,he L h,map_natCast]

omit [NumberField E] in
theorem lower_residue {s L : ℕ} (h : L ≤ s) (x : Local p E) :
    reduce (pow_dvd_pow p.val h) (residue p E s x) = residue p E L x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul a t =>
    change reduce _ (modO _ a * reducePadic p E s t) = modO _ a * reducePadic p E L t
    rw [map_mul,reduce_modO,reduce_padic h]

end
end Erdos366.BlockFlag
