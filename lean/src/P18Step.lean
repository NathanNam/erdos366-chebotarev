import P18Basic
import P18Free

namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Global366 Global366.Jet

variable {S A ι : Type} [CommRing S] [CommRing A] {m : ℕ}
variable (ξ : ι → S) (θ : ι → S →+* A) (L : Col S m →ₗ[S] (ι → S))

def PrincipalRead (k : ι → ℕ) (i : ι) : Prop :=
  ∃ z : A, z ≠ 0 ∧ ∀ a, a ∈ readings ξ θ L k i ↔ z ∣ a

theorem next_zero [DecidableEq ι] (k : ι → ℕ) (i : ι) (x : Col S m)
    (hx : requests ξ L k x = 0) (hr : IsRegular (ξ i))
    (hker : ∀ a, θ i a = 0 ↔ ξ i ∣ a)
    (z : S) (he : L x i = ξ i ^ k i * z) :
    requests ξ L (bump k i) x = 0 ↔ θ i z = 0 := by
  rw [req_zero, hker]
  constructor
  · intro h
    have hi := h i
    simp only [bump,ite_true,he,pow_succ] at hi
    obtain ⟨a,ha⟩ := hi
    exact ⟨a,(hr.pow (k i)).left (ha.trans (mul_assoc ..))⟩
  · intro h j
    by_cases hj : j = i
    · subst j
      simp only [bump,ite_true,he,pow_succ]
      exact mul_dvd_mul_left _ h
    simpa [bump,hj] using (req_zero ξ L k x).mp hx j

variable [IsDomain A] [ValuationRing A] [DecidableEq ι]

/-- Divide the row after parametrizing the *whole* old kernel.
The witness need not be a minimum. -/
theorem next_frame (k : ι → ℕ) (i : ι) (hr : IsRegular (ξ i))
    (hker : ∀ a, θ i a = 0 ↔ ξ i ∣ a) (hs : Function.Surjective (θ i))
    (hw : Witness ξ θ L k i) (hb : Framed ξ L k) :
    PrincipalRead ξ θ L k i ∧ Framed ξ L (bump k i) := by
  obtain ⟨B,hB,hb⟩ := hb
  have old (x) : requests ξ L k (B x) = 0 := (hb _).mp ⟨x,rfl⟩
  have hr' := (hr.pow (k i)).left
  obtain ⟨f,hf⟩ := divided hr' ((LinearMap.proj i).comp (L.comp B))
    (fun x => (req_zero ..).mp (old x) i)
  change ∀ x, L (B x) i = ξ i ^ k i * f x at hf
  have exact_read (a) : a ∈ readings ξ θ L k i ↔ ∃ x, θ i (f x) = a := by
    constructor
    · rintro ⟨c,z,hc,he,rfl⟩
      obtain ⟨x,rfl⟩ := (hb _).mpr hc
      exact ⟨x,congrArg (θ i) (hr' ((hf x).symm.trans he))⟩
    · rintro ⟨x,rfl⟩
      exact ⟨B x,f x,old x,hf x,rfl⟩
  have hn : ∃ x, θ i (f x) ≠ 0 := by
    obtain ⟨c,z,hc,he,hz⟩ := hw
    obtain ⟨x,hx⟩ := (exact_read (θ i z)).mp ⟨c,z,hc,he,rfl⟩
    exact ⟨x,hx.symm ▸ hz⟩
  obtain ⟨v,D,hv,hd,hD,hk⟩ := free_pivot (θ i) hs (ξ i) hr hker f hn
  constructor
  · refine ⟨θ i (f v),hv,fun a => ?_⟩
    rw [exact_read]
    constructor
    · rintro ⟨x,rfl⟩
      exact hd x
    · rintro ⟨a,rfl⟩
      obtain ⟨s,rfl⟩ := hs a
      exact ⟨s • v,by rw [map_smul,smul_eq_mul,map_mul,mul_comm]⟩
  · refine ⟨B.comp D,hB.comp hD,fun x => ?_⟩
    constructor
    · rintro ⟨y,rfl⟩
      exact (next_zero ξ θ L k i _ (old (D y)) hr hker _ (hf _)).mpr ((hk _).mp ⟨y,rfl⟩)
    · intro h
      have hx : requests ξ L k x = 0 := by
        change reduceAt ξ k (L x) = 0
        rw [← drop_reduce ξ k i]
        change dropAt ξ k i (requests ξ L (bump k i) x) = _
        rw [h,map_zero]
      obtain ⟨y,rfl⟩ := (hb _).mpr hx
      obtain ⟨u,rfl⟩ := (hk y).mpr ((next_zero ξ θ L k i _ (old y) hr hker _ (hf y)).mp h)
      exact ⟨u,rfl⟩

end
end Erdos366.Layer
