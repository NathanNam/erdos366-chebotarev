import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

namespace Erdos366.Product
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {X : ι → Type} {A : ∀ i, Env (X i)}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {δ : Type} [Fintype δ]

/-- Spectral 7481–7489. Restoring the enlarged readings from the
dominated ones costs at most the sum of the individual defects. -/
theorem recover_cost (P Q : δ → Read L A) (c b : δ → Asymptotic u)
    (hcost : (Finset.univ.sup P).cost = ∑ i, c i)
    (hu : ∀ i, (Q i).UB ⊥ (b i)) (hd : ∀ i, (P i).UB (Q i) (c i - b i)) :
    (Finset.univ.sup Q).cost = ∑ i, b i := by
  apply le_antisymm
  · have h := (Read.ub_finset_sup (R := Q) (S := fun _ => ⊥) (e := b)
      (d := Finset.univ) (fun i _ => hu i)).cost
    rwa [Finset.sup_bot,Read.cost_bot,zero_add] at h
  · have h := (Read.ub_finset_sup (R := P) (S := Q) (e := fun i => c i - b i)
      (d := Finset.univ) (fun i _ => hd i)).cost
    rw [hcost,Finset.sum_sub_distrib] at h
    simpa only [sub_sub_cancel] using sub_le_iff_le_add.mpr h

end
end Erdos366.Product
