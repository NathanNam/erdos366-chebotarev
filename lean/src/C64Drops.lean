import OAI.NumberTheory.Beal.JetBounds.BoundedProbes

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]

def mult (z : ∀ i, X i) : ∀ i, X i →+ X i := fun i => AddMonoidHom.mulLeft (z i)

theorem pull_nat (P : BProbe L I X) (n : ℕ) : P.pull (mult (fun _ => n)) ≤ P := by
  induction n with
  | zero =>
    have h : mult (X := X) (fun _ => (0:ℕ)) = 0 := by
      funext i
      ext x
      simp [mult]
    rw [h,BProbe.pull_zero]
    exact bot_le
  | succ n ih =>
    have h : mult (X := X) (fun _ => (n+1 : ℕ)) =
        mult (X := X) (fun _ => n) + (fun i => AddMonoidHom.id (X i)) := by
      funext i
      ext x
      simp [mult,add_mul]
    rw [h]
    exact (BProbe.pull_add_le P _ _).trans (sup_le ih (BProbe.pull_id P).le)

def stage (P : BProbe L I X) (z : ∀ i, X i) (k : ℕ) :=
  P.pull (mult (fun i => z i ^ k))

theorem stage_zero (P : BProbe L I X) (z : ∀ i, X i) : stage P z 0 = P := by
  unfold stage
  refine Eq.trans ?_ (BProbe.pull_id P)
  exact BProbe.pull_congr _ (.of_forall fun i x => by simp [mult])

theorem stage_succ (P : BProbe L I X) (z : ∀ i, X i) (k : ℕ) :
    stage P z (k+1) = (stage P z k).pull (mult z) := by
  unfold stage
  rw [BProbe.pull_pull]
  exact BProbe.pull_congr _ (.of_forall fun i x => by simp [mult,pow_succ,mul_assoc])

theorem stage_killed (P : BProbe L I X) {z : ∀ i, X i} {k : ℕ}
    (hz : ∀ i, z i ^ k = 0) : stage P z k = ⊥ := by
  refine Eq.trans ?_ (BProbe.pull_zero P)
  exact BProbe.pull_congr _ (.of_forall fun i x => by simp [mult,hz])

/-- Successive losses decrease. If even the last loss is at least A,
the first loss is at least A and at least kA survives it. -/
theorem drops (P : BProbe L I X) {z : ∀ i, X i} (hs : P.pull (mult z) ≤ P)
    {A : ℝ} (k : ℕ)
    (h : A ≤ (stage P z k).cap - (stage P z (k+1)).cap) :
    A ≤ P.cap - (P.pull (mult z)).cap ∧ k*A ≤ (P.pull (mult z)).cap := by
  induction k generalizing P with
  | zero =>
    rw [stage_succ,stage_zero] at h
    exact ⟨h,by simpa using BProbe.cap_nonneg (P.pull (mult z))⟩
  | succ k ih =>
    have e (n : ℕ) : stage P z (n+1) = stage (P.pull (mult z)) z n := by
      unfold stage
      rw [BProbe.pull_pull]
      exact BProbe.pull_congr _ (.of_forall fun i x => by simp [mult,pow_succ',mul_assoc])
    rw [e (k+1),e k] at h
    obtain ⟨ha,hb⟩ := ih _ (BProbe.pull_mono _ hs) h
    refine ⟨ha.trans (BProbe.pull_loss_mono _ hs),?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith

theorem first_loss (P : BProbe L I X) {z : ∀ i, X i} (hs : P.pull (mult z) ≤ P)
    {A : ℝ} (k : ℕ) (hz : ∀ i, z i ^ (k+1) = 0)
    (hfull : P.cap = (k+1:ℝ)*A) (hlast : A ≤ (stage P z k).cap) :
    P.cap - (P.pull (mult z)).cap = A := by
  have ht := drops P hs (A := A) k (by rw [stage_killed P hz,BProbe.cap_bot,sub_zero]; exact hlast)
  rw [add_mul,one_mul] at hfull
  linarith [ht.1,ht.2]

end
end Erdos366.Columns
