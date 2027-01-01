import IsolateSupport

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
variable (n j : ℕ) (d : Listing (Aut K)) (f : Event (Aut K) → ℕ)

def eventAt (t : ℕ) (b : Bool) (h : Aut K) : Event (Aut K) :=
  ⟨h,b,Interlace.mesh n j t,Interlace.mesh n j (t+1)⟩

theorem phase_sum (t : ℕ) (b : Bool) :
    ((Interlace.phase (d.seq t b) b (Interlace.mesh n j t) (Interlace.mesh n j (t+1))).map f).sum =
    ∑ h, f (eventAt n j t b h) := by
  have he : (d.seq t b).toFinset = univ := by
    ext g
    simp [d.full t b g]
  rw [← he,List.sum_toFinset _ (d.unique t b),Interlace.phase,List.map_map]
  rfl

theorem by_round (m : ℕ) :
    ((schedule d n j m).map f).sum =
    ∑ t ∈ range m, ∑ b : Bool, ∑ h, f (eventAt n j t b h) := by
  induction m with
  | zero => simp [schedule]
  | succ m ih =>
    rw [schedule,List.map_append,List.sum_append,ih,List.map_append,List.sum_append,
      phase_sum,phase_sum,sum_range_succ,Fintype.sum_bool]

theorem by_actor :
    ((schedule d n j j).map f).sum =
    ∑ h, ∑ t : Fin j, ∑ b : Bool, f (action n t h b) := by
  rw [by_round,← Fin.sum_univ_eq_sum_range]
  simp_rw [show ∀ t : Fin j, (∑ b : Bool, ∑ h, f (eventAt n j t.val b h)) =
    ∑ h, ∑ b : Bool, f (eventAt n j t.val b h) from fun _ => sum_comm]
  rw [sum_comm]
  rfl

end Census

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.phase_sum
#print axioms Census.by_round
#print axioms Census.by_actor
