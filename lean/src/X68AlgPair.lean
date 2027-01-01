import T68Ideal

namespace Erdos366.Scale
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open NumberField
open Erdos366.Columns Erdos366.Jets Erdos366.Action Erdos366.Cyclic
open Erdos366.Rho Erdos366.Sep Erdos366.Frob Erdos366.Tile

section
variable {R : Type} [CommRing R] {x y z t : R} {a b n : ℕ}

/-- Retain both exponents in the binomial estimate, including the endpoints. -/
theorem span_power (hx : x ∈ Ideal.span ({y,t} : Set R)) (h : a + b ≤ n + 1) :
    x ^ n ∈ Ideal.span ({y ^ a,t ^ b} : Set R) := by
  obtain ⟨d,e,he⟩ := Ideal.mem_span_pair.mp hx
  rw [← he,add_pow]
  refine Ideal.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  by_cases hle : a ≤ i
  · obtain ⟨s,hs⟩ := pow_dvd_pow y hle
    apply Ideal.mem_span_pair.mpr
    rw [mul_pow,hs]
    exact ⟨d^i*s*(e*t)^(n-i)*(n.choose i : R),0,by ring⟩
  · have hb : b ≤ n-i := by omega
    obtain ⟨s,hs⟩ := pow_dvd_pow t hb
    apply Ideal.mem_span_pair.mpr
    rw [mul_pow e,hs]
    exact ⟨0,(d*y)^i*e^(n-i)*s*(n.choose i : R),by ring⟩

theorem span_chain (hx : x ∈ Ideal.span ({y,t} : Set R))
    (hy : y ∈ Ideal.span ({z,t} : Set R)) :
    x ∈ Ideal.span ({z,t} : Set R) := by
  obtain ⟨a,b,ha⟩ := Ideal.mem_span_pair.mp hx
  obtain ⟨c,d,hc⟩ := Ideal.mem_span_pair.mp hy
  exact Ideal.mem_span_pair.mpr ⟨a*c,a*d+b,by rw [← ha,← hc]; ring⟩

theorem cancel_coprime (h : 1 ∈ Ideal.span ({z,t} : Set R)) (hxy : y ∣ x * z) :
    x ∈ Ideal.span ({y,t} : Set R) := by
  obtain ⟨a,b,ha⟩ := Ideal.mem_span_pair.mp h
  obtain ⟨c,hc⟩ := hxy
  refine Ideal.mem_span_pair.mpr ⟨a*c,x*b,?_⟩
  calc
    _ = a*(y*c) + (x*b)*t := by ring
    _ = x*(a*z+b*t) := by rw [← hc]; ring
    _ = x := by rw [ha,mul_one]

end

variable {p : Nat.Primes} {F : Fontaine p} {S : Type} [CommRing S] {ι : F.A →+* S}

/-- Compare any two elements modulo the slot parameter, on the entire ring. -/
theorem compare_eval (A : Jets.Place (F := F) ι) (x y : S) (h : ‖A.e x‖ ≤ ‖A.e y‖) :
    x ∈ Ideal.span ({y,A.ξ} : Set S) := by
  obtain ⟨u,hu,a,ha,he⟩ := cut_lift A x
  obtain ⟨v,hv,b,hb,hf⟩ := cut_lift A y
  rw [← he,← hf] at h
  obtain ⟨c,hc⟩ := cut_dvd A hu hv h
  exact Ideal.mem_span_pair.mpr ⟨c,a-c*b,by rw [ha,hb,hc]; ring⟩

end
end Erdos366.Scale
