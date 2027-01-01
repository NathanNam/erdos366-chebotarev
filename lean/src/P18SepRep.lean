import P18Sep

/-! Prime-local coefficients at all slots. A natural denominator
coprime to p acts by a unit on the actual coefficient ring. -/
namespace Erdos366.Layer
open NumberField Global366 Global366.Jet.L63
open OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {E : Type} [Field E] {p : Nat.Primes}

def Represents (p : Nat.Primes) (x : E) (a : (prism p).R E) : Prop :=
  ∃ (n : ℕ) (z : 𝓞 E), n.Coprime p.val ∧ (n : E) * x = (z : E) ∧
    (n : (prism p).R E) * a = (prism p).const E z

theorem denominator_unit (p : Nat.Primes) (E : Type) [Field E] {n : ℕ}
    (hn : n.Coprime p.val) : IsUnit (n : (prism p).R E) := by
  have h : IsUnit (n : (prism p).A) := by
    apply (prism p).unit_atShift (s := 0)
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    exact hn.symm
  simpa only [map_natCast] using h.map ((prism p).incl E)

theorem represents_of_denominator (p : Nat.Primes) {x : E} {n : ℕ} {z : 𝓞 E}
    (hn : n.Coprime p.val) (hz : (n : E) * x = (z : E)) :
    ∃ a : (prism p).R E, Represents p x a := by
  obtain ⟨a, ha⟩ := (denominator_unit p E hn).dvd (a := (prism p).const E z)
  exact ⟨a, n, z, hn, hz, ha.symm⟩

section
variable {x y : E} {a b : (prism p).R E}

theorem Represents.add (hx : Represents p x a) (hy : Represents p y b) :
    Represents p (x+y) (a+b) := by
  obtain ⟨n,z,hn,hz,ha⟩ := hx
  obtain ⟨m,w,hm,hw,hb⟩ := hy
  refine ⟨n*m, m*z + n*w, hn.mul_left hm, ?_, ?_⟩
  · change _ = algebraMap (𝓞 E) E _
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, Nat.cast_mul]
    change _ = (m : E) * (z : E) + (n : E) * (w : E)
    rw [← hz, ← hw]
    ring
  · rw [map_add, map_mul, map_mul, map_natCast, map_natCast, Nat.cast_mul, ← ha, ← hb]
    ring

theorem Represents.mul_const (hx : Represents p x a) (v : 𝓞 E) :
    Represents p (x * (v : E)) (a * (prism p).const E v) := by
  obtain ⟨n,z,hn,hz,ha⟩ := hx
  refine ⟨n, z*v, hn, ?_, ?_⟩
  · rw [← mul_assoc, hz]
    exact (map_mul (algebraMap (𝓞 E) E) z v).symm
  · rw [← mul_assoc, ha, map_mul]

theorem Represents.sum {m : ℕ} {x : Fin m → E} {a : Fin m → (prism p).R E}
    (h : ∀ j, Represents p (x j) (a j)) :
    Represents p (∑ j, x j) (∑ j, a j) := by
  suffices ∀ t : Finset (Fin m), Represents p (∑ j ∈ t, x j) (∑ j ∈ t, a j) from this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨1,0,by simp,by simp,by simp⟩
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j).add ih

theorem Represents.zero (hx : Represents p x a) (h : x = 0) : a = 0 := by
  obtain ⟨n,z,hn,hz,ha⟩ := hx
  have h0 : z = 0 := by
    apply RingOfIntegers.coe_injective
    rw [map_zero]
    exact hz.symm.trans (by rw [h, mul_zero])
  rw [h0, map_zero] at ha
  exact (denominator_unit p E hn).mul_right_eq_zero.mp ha

theorem Represents.nonzero [CharZero E] (hx : Represents p x a) (h : x ≠ 0)
    (s : ℤ) (g : Fontaine.Branch p E) : slotEv (prism p) s g a ≠ 0 := by
  obtain ⟨n,z,hn,hz,ha⟩ := hx
  have hn0 : n ≠ 0 := fun e => (p.prop.coprime_iff_not_dvd.mp hn.symm) (e.symm ▸ dvd_zero _)
  have h0 : (z : E) ≠ 0 := by rw [← hz]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hn0) h
  intro he
  have hv := congrArg (slotEv (prism p) s g) ha
  rw [map_mul, he, mul_zero, slotEv, Fontaine.pair_const] at hv
  exact h0 (g.injective (hv.symm.trans (map_zero g).symm))

end
end
end Erdos366.Layer
