import FieldAny
import CostSingles

namespace Global366.SlotEnergy.Component.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Read366 Profile366 Fontaine93 Finset Weighted93
open Splice.Cross.Tail Splice.Cross.Tail.Sink Splice.Cross.Tail.Sink.Exchange.Census.Pivot
open MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {F : Type} [Field F] [NumberField F] {a b M : ℕ} {R : Idx → ℂ}
  {Z : F} {U : Idx → F} {e : F →ₐ[ℚ] ℂ} {V : Idx → Family F}
  {x y : F} {A : ℤ} {p : Nat.Primes} {δ : ℝ}
variable {u : F}
open Real

theorem top_single (ha : 2^60 ≤ a) (hp : 5 ≤ p.val)
    (hm : (a-1).factorization p.val = 1)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):F) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (v : PPlace F p.val) :
    localTop (1-u) (Z-Z^2*u) p v = -(4/15)*log p.val := by
  have hd (t : Test p) (ht : Fits t (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u))) :
      VExact p.val ((prism p).D t.s) (-1/2) := by
    have hz' : (atPlace p v Z)^2 + atPlace p v Z + 1=0 := by simpa using congrArg (atPlace p v) hz
    rw [map_sub,map_one,map_sub,map_mul,map_pow] at ht
    obtain ⟨h1,h2⟩ := Cost.simple_root ha hp hm hu v
    exact Cost.simple_chart (prism p) hp hz' h1 h2 ht
  have h0 := Cost.simple_one_zero ha hp (Cost.away ha hm) hz hu hn v
  obtain ⟨t,ht,_,he,hmax⟩ := top_attained hn p v
  rw [← he]
  apply le_antisymm (Cost.simple_net_le hn hp v ht (hd t ht) h0)
  obtain ⟨s,hs,hs',_⟩ := grid_greatest hn p v
  rw [← Cost.simple_grid_eq hn hp v hd h0,← hs']
  exact hmax _ hs.1

theorem top_repeated (ha : 2^60 ≤ a) (hp : 5 ≤ p.val) (hd : p.val ∣ a-1)
    (hm : 2 ≤ (a-1).factorization p.val)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):F) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (v : PPlace F p.val) :
    0 ≤ localTop (1-u) (Z-Z^2*u) p v := by
  have hadj : a-1+1=a := by omega
  obtain ⟨t,_,_,he,hmax⟩ := top_attained hn p v
  obtain ⟨s,hs,_,hs',_⟩ := cost_free_witness hadj (by omega) hp
    (cost_free_coprime hadj hd) (Or.inr hm) hz hu v
  exact hs'.symm.trans_le ((hmax _ hs.1).trans_eq he)

theorem top_removed (ha : 2^60 ≤ a) (hp : 5 ≤ p.val) (hd : p.val ∣ a-1)
    (hexc : p.val ≠ 11 ∧ p.val ≠ 2989634281)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):F) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (v : PPlace F p.val) :
    localTop (1-u) (Z-Z^2*u) p v = -(4/15)*log (Cost.single a p) := by
  by_cases hm : (a-1).factorization p.val = 1
  · rw [Cost.single,ite_eq_left ⟨hp,hm⟩,top_single ha hp hm hz hu hn v]
  have hd' := (p.prop.dvd_iff_one_le_factorization (by omega : a-1≠0)).mp hd
  rw [Cost.single,ite_eq_right (by simp [hm]),Nat.cast_one,log_one,mul_zero]
  obtain ⟨t,ht,_,he,_⟩ := top_attained hn p v
  exact le_antisymm (he.symm.trans_le (cost_free_predecessor_nonpos ha
    (by omega : a-1+1=a) hp hd hz hu hn hexc v ht))
      (top_repeated ha hp hd (by omega) hz hu hn v)

#check top_removed

end
end Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.Joint
#print axioms top_single
#print axioms top_repeated
#print axioms top_removed
