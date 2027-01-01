import Restore78

namespace Erdos366.CollisionGate
open NumberField OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate
open Erdos366.AgreeGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A full rectangular readout covers the actual digit tuples at every supported
place. The equality of the two cardinalities suffices for unique decoding. -/
theorem digit_transfer {E : Type} [Field E] [NumberField E]
    {b r : ℕ} (hb : 0 < b) (hr : r ≤ b) (H p : ℕ)
    (s : Finset (FinPlace E)) (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ)
    (k : ↥s → ℕ) (hk : ∀ v, v.val.resPrime.val ^ k v ∣ H)
    {I : Type} [Finite I] (f : I → Fin b → 𝓞 E)
    (cover : Function.Surjective (fun a => observe hr H p (f a))) :
    let A := actual s hb δ h
    let n := fun v : ↥s => b*(v.val.e*k v) + if v.val.resPrime.val = p then r else 0
    let read := fun a => reduction A n (vector b δ (f a))
    Function.Surjective read ∧
      (Nat.card I = Nat.card (Batch (localData A) n) → Function.Bijective read) := by
  intro A n read
  have onto' : Function.Surjective read := by
    intro w
    obtain ⟨x,hx⟩ := ((actual_onto s hb δ h n).comp (vector_onto hb δ)) w
    obtain ⟨a,ha⟩ := cover (observe hr H p x)
    refine ⟨a,Eq.trans ?_ hx⟩
    apply same_vector A n x (f a)
    intro v i
    have low : (H : 𝓞 E) ∣ (f a i - x i) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun (observe_low hr ha) i))
    have base := ramified v.val (hk v)
    have ordinary := dvd_trans (local_power v.val (h v.val v.property) base)
      (map_dvd (embed v.val) low)
    dsimp only [n]
    by_cases ep : v.val.resPrime.val = p
    · rw [ite_eq_left ep]
      by_cases ir : i.val < r
      · have high : ((H*p:ℕ) : 𝓞 E) ∣ (f a i - x i) :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
            (congrFun (congrArg Prod.fst ha) (⟨i.val,ir⟩ : Fin r)))
        have big : ((H*p:ℕ) : 𝓞 E) ∈ v.val.asIdeal ^ (v.val.e*k v+1) := by
          rw [pow_succ,Nat.cast_mul,← ep]
          exact Ideal.mul_mem_mul base v.val.resPrime_mem
        exact ⟨v.val.e*k v+1,by rw [Nat.mul_add,Nat.mul_one];omega,
          dvd_trans (local_power v.val (h v.val v.property) big) (map_dvd (embed v.val) high)⟩
      · exact ⟨v.val.e*k v,by omega,ordinary⟩
    · rw [ite_eq_right ep]
      exact ⟨v.val.e*k v,by omega,ordinary⟩
  exact ⟨onto',fun size => (Nat.bijective_iff_surjective_and_card read).mpr ⟨onto',size⟩⟩

#print axioms digit_transfer
end
end Erdos366.CollisionGate
