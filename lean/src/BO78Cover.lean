import BO78Family

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped Classical
open IsLocalRing Erdos366.AgreeGate Erdos366.VectorGate
variable {O V : Type} [CommRing O] {b : ℕ} (A : Sites O V b)

/-- A first-order approximation simultaneous at all the places. -/
def AtOne :=
  ∀ x : ∀ v, localRingAt A v, ∃ y : globalRing A, ∀ v,
    (localData A v).t ∣ x v - atPlace A v y

theorem at_one {d : V → ℕ} (pos : ∀ v, 0 < d v)
    (sur : Function.Surjective (reduction A d)) : AtOne A := by
  intro x
  obtain ⟨y,e⟩ := sur (fun v => reduceAt (localData A v) (d v) (x v))
  refine ⟨y,fun v => dvd_trans (dvd_pow_self _ (pos v).ne') ?_⟩
  exact (reduces (localData A v) _ _).mp (congrFun e.symm v)

/-- The element adjoined globally is the same digit step locally.
Subtract the first approximation and divide once at each place. -/
theorem lift_layers (first : AtOne A) (N : ℕ) (x : ∀ v, localRingAt A v) :
    ∃ y : globalRing A, ∀ v, (localData A v).t ^ N ∣ x v - atPlace A v y := by
  induction N generalizing x with
  | zero => exact ⟨0,fun v => by rw [pow_zero];exact one_dvd _⟩
  | succ N ih =>
    obtain ⟨y,h⟩ := first x
    choose u hu using h
    obtain ⟨z,f⟩ := ih u
    refine ⟨y + root b A.delta * z,fun v => ?_⟩
    rw [map_add,map_mul,at_root,← sub_sub,hu]
    erw [← mul_sub,pow_succ']
    exact mul_dvd_mul_left _ (f v)

theorem all_lengths [Fintype V] (first : AtOne A) (n : V → ℕ) :
    Function.Surjective (reduction A n) := by
  intro x
  have l (v : V) : ∃ y : localRingAt A v, reduceAt (localData A v) (n v) y = x v :=
    Ideal.Quotient.mk_surjective (x v)
  choose u hu using l
  obtain ⟨y,e⟩ := lift_layers A first (Finset.univ.sup n) u
  refine ⟨y,funext fun v => ?_⟩
  rw [reduction_at,← hu v]
  exact ((reduces (localData A v) _ _).mpr
    (dvd_trans (pow_dvd_pow _ (Finset.le_sup (f := n) (Finset.mem_univ v))) (e v))).symm

theorem log_card [Fintype V] (n : V → ℕ) :
    Real.log (Nat.card (Batch (localData A) n)) = size (fields A) n := by
  let e : Erdos366.RawPacket.Words (fields A) n ≃ Batch (localData A) n :=
    Equiv.piCongrRight (fun v => wordEquiv (localData A v) (n v))
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Erdos366.RawPacket.volume_card]
  simp only [Erdos366.RawPacket.volume,size,Nat.card_eq_fintype_card]

end
end Erdos366.RingGate
