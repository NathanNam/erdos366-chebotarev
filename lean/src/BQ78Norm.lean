import Read78

namespace Erdos366.BatchGate
open NumberField OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate
open Erdos366.AgreeGate Erdos366.CollisionGate
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E]

open IsLocalRing

def residueMap (v : FinPlace E) : 𝓞 E →+* ResidueField (IntegersAt v) :=
  (IsLocalRing.residue _).comp (embed v)

theorem kernel (v : FinPlace E) : RingHom.ker (residueMap v) = v.asIdeal := by
  ext x
  rw [RingHom.mem_ker]
  change residue _ (embed v x) = 0 ↔ _
  rw [← map_zero (residue (IntegersAt v)),Local.residue_eq_iff_norm,sub_zero]
  change ‖algebraMap E v.place.Completion (x:E)‖ < 1 ↔ _
  rw [Place.norm_algebraMap]
  exact v.abv_lt_one_iff x

theorem residue_onto (v : FinPlace E) : Function.Surjective (residueMap v) := by
  intro y
  let a := chooseRep y
  let f : ∀ w : FinPlace E, w.place.Completion := fun w =>
    if e : w = v then e.symm ▸ (a : v.place.Completion) else 0
  have fv : f v = a := by simp [f]
  have le : ∀ w ∈ ({v} : Finset (FinPlace E)), ‖f w‖ ≤ 1 := by
    intro w hw
    rw [Finset.mem_singleton.mp hw,fv]
    exact Local.norm_coe_le_one a
  obtain ⟨z,hz⟩ := FinPlace.approx_integer_set (Finset.finite_toSet {v}) f le
    (ε := fun _ => 1) (fun _ _ => zero_lt_one)
  refine ⟨z,Eq.trans ?_ (chooseRep_spec y)⟩
  change residue _ (embed v z) = residue _ a
  rw [Local.residue_eq_iff_norm]
  have t := hz v (Finset.mem_singleton_self _)
  rw [fv] at t
  exact t

theorem local_size (v : FinPlace E) :
    Nat.card (ResidueField (IntegersAt v)) = v.resPrime.val ^ v.f := by
  have e := RingHom.quotientKerEquivOfSurjective (residue_onto v)
  rw [← Nat.card_congr e.toEquiv,kernel]
  exact v.absNorm_eq

theorem batch_card {O V : Type} [CommRing O] [Fintype V] {b : ℕ} (A : Sites O V b)
    (n : V → ℕ) :
    Nat.card (Batch (localData A) n) = ∏ v, Nat.card (fields A v) ^ n v := by
  let e : Erdos366.RawPacket.Words (fields A) n ≃ Batch (localData A) n :=
    Equiv.piCongrRight (fun v => wordEquiv (localData A v) (n v))
  rw [← Nat.card_congr e]
  change Nat.card (∀ v, Fin (n v) → fields A v) = _
  rw [Nat.card_pi]
  simp only [Nat.card_fun,Nat.card_fin]

end
end Erdos366.BatchGate
