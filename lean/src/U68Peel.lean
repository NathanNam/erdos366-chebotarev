import U68Ring
import Mathlib.Tactic.LinearCombination

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366.Jet.L63 OAI.NumberTheory.Beal.Jets
variable {p : Nat.Primes} {F : Fontaine p} {S : Type} [CommRing S] {ι : F.A →+* S}
variable (A B : Place (F := F) ι)

variable {v : F.A}

theorem peel_iff {x d : S} {u : F.A} (hv : v ∈ F.T) (hv0 : v ≠ 0)
    (hu : u ∈ F.T) (he : x = B.ξ*d + ι u) (k : ℕ) :
    x ∈ jet B (ι v) (k+1) ↔
    ‖B.e x‖ ≤ ‖B.e (ι v)‖ ∧ d ∈ jet B (ι v) k := by
  have lift (h : ‖B.e x‖ ≤ ‖B.e (ι v)‖) : ι v ∣ ι u := by
    rw [he,map_add,map_mul,at_zero,zero_mul,zero_add] at h
    exact cut_dvd B hu hv h
  constructor
  · intro h
    have hx := pair_bound B h
    refine ⟨hx,?_⟩
    obtain ⟨r,hr⟩ := lift hx
    obtain ⟨b,c,hc⟩ := Ideal.mem_span_pair.mp h
    have hh : ι v ∣ B.ξ * (d-c*B.ξ^k) := by
      refine ⟨b-r,?_⟩
      rw [he,hr,pow_succ] at hc
      linear_combination -hc
    obtain ⟨z,hz⟩ := cut_regular B (cut_ne B hv hv0) _ hh
    exact Ideal.mem_span_pair.mpr ⟨z,c,by rw [mul_comm z,← hz,sub_add_cancel]⟩
  · rintro ⟨hx,hd⟩
    obtain ⟨r,hr⟩ := lift hx
    obtain ⟨b,c,hc⟩ := Ideal.mem_span_pair.mp hd
    refine Ideal.mem_span_pair.mpr ⟨B.ξ*b+r,c,?_⟩
    rw [he,hr,← hc,pow_succ]
    ring

/-- Digit lifts chosen once, before the target cutoff is specified. -/
def Digits (b : ℕ → S) : Prop :=
  ∀ i, ∃ u ∈ F.T, b i = B.ξ*b (i+1) + ι u

theorem digit_exists (x : S) : ∃ b : ℕ → S, b 0 = x ∧ Digits B b := by
  have step (y : S) : ∃ d, ∃ u ∈ F.T, y = B.ξ*d + ι u := by
    obtain ⟨u,hu,d,hd,_⟩ := cut_lift B y
    exact ⟨d,u,hu,hd⟩
  choose f hf using step
  exact ⟨fun i => Nat.rec x (fun _ y => f y) i,rfl,fun _ => hf _⟩

theorem digit_test (hv : v ∈ F.T) (hv0 : v ≠ 0) {b : ℕ → S}
    (hb : Digits B b) (k i : ℕ) :
    b i ∈ jet B (ι v) k ↔ ∀ r < k, ‖B.e (b (i+r))‖ ≤ ‖B.e (ι v)‖ := by
  induction k generalizing i with
  | zero =>
    exact iff_of_true (Ideal.mem_span_pair.mpr ⟨0,b i,by simp⟩) (fun _ h => by omega)
  | succ k ih =>
    obtain ⟨u,hu,he⟩ := hb i
    rw [peel_iff B hv hv0 hu he,ih]
    constructor
    · rintro ⟨hx,hr⟩ (_|r) hl
      · exact hx
      · rw [show i+r.succ = i+1+r by omega]
        exact hr r (by omega)
    · intro hh
      refine ⟨hh 0 (by omega),fun r hr => ?_⟩
      rw [show i+1+r = i+r.succ by omega]
      exact hh r.succ (by omega)

theorem all_orders {u : F.A} (hu : u ∈ F.T) (hv : v ∈ F.T) (hv0 : v ≠ 0)
    {b : ℕ → S} {j : ℕ} (h0 : b 0 = A.ξ^j) (hb : Digits B b) {k : ℕ} (hk : 1 ≤ k) :
    jet A (ι u) j ≤ jet B (ι v) k ↔
      ‖B.e (ι u)‖ ≤ ‖B.e (ι v)‖ ∧ ∀ r < k, ‖B.e (b r)‖ ≤ ‖B.e (ι v)‖ := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [ring_test A B hu hv,← h0,digit_test B hv hv0 hb]
  simp only [Nat.zero_add]

end
end Erdos366.Jets
