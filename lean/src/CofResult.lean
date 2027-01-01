import CofSharp
import CofBalance

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open VariableScan

theorem full_certificate (hc : ∀ a, Domain 200 a → Certificate a (a-1) 0.0000007 0.02758)
    (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hd := VariableScan.outside (k:=200) (by decide) scan hm h2 h3
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  exact (not_le.mpr (full_margin hd)) (certificate_bound hd.2.2.2.1.le h (hc (m+1) hd))

theorem short_certificate (hc : ∀ a, ShortInputs a → Certificate a (a-1) 0.000001 0.000010)
    (scan : ShortScan) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  have hd := VariableScan.outside (k:=192) le_rfl (short_base scan) hm h2 h3
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  obtain ⟨x,y,z,hx,hy,hz,hs,he,hw⟩ := cube_full_factors (n:=m+1) (Nat.succ_pos m) h3
  have hw' : 7*2^192 < 6*Weighted93.weight (m+1) := by
    by_contra! hle
    rw [hw] at hle
    have hh := scan x y z hx hy hz hs (by omega) hle
    rw [← he,Nat.add_sub_cancel] at hh
    exact hh h2
  exact (not_le.mpr (short_margin hw')) (certificate_bound hd.2.2.2.1.le h (hc (m+1) ⟨hd,hw'⟩))

theorem recover_certificate (hc : LengthComparison) (scan : ShortScan) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  short_certificate (fun a hd => cert_of_length hc (by have := hd.1.2.2.2.1; omega)
    (by have := hd.1.2.2.2.1; omega) (.inr (by have := hd.1.2.2.2.1; omega)) (by norm_num) (by norm_num)) scan


#check full_certificate
#check short_certificate
#check recover_certificate

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms full_certificate
#print axioms short_certificate
#print axioms recover_certificate
