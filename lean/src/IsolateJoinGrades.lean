import IsolateJoinActive

namespace Global366.SlotEnergy.Component.Join
open Submodule GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K I J P Q : Type} [Field K]

variable {e : I ↪ J} {f : P ↪ Q} {q : P → ℕ} {s : Q → ℕ}
  {A : P → I → K} {B : Q → J → K} {M : I → I → K} {N : J → J → K}
  {p o : I → ℕ} {r u : J → ℕ}

theorem padded_target (ho : Supported e o u) (hp : Preserves e p r)
    (hm : ∀ i, 0 < o i → N (e i) = pad e (M i)) {k : ℕ} (hk : 0 < k) (i : I) :
    (pad e) '' {v | ∃ a, k ≤ o a ∧ p a = p i ∧ M a = v} =
    {v | ∃ a, k ≤ u a ∧ r a = r (e i) ∧ N a = v} := by
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,hr,rfl⟩,rfl⟩
    exact ⟨e a,by rw [ho.inside]; exact ha,(ranks e hp _ _).mp hr,hm a (hk.trans_le ha)⟩
  · rintro ⟨j,hj,hr,rfl⟩
    obtain ⟨a,rfl⟩ := ho.outside j (hk.trans_le hj)
    rw [ho.inside] at hj
    exact ⟨_,⟨a,hj,(ranks e hp _ _).mpr hr,rfl⟩,(hm a (hk.trans_le hj)).symm⟩

theorem transfer (hs : Supported f q s) (hb : ∀ i, 0 < q i → B (f i) = pad e (A i))
    (ho : Supported e o u) (hp : Preserves e p r)
    (hm : ∀ i, 0 < o i → N (e i) = pad e (M i))
    (ha : Adapted p A q M o) : Adapted r B s N u := by
  intro k hk t
  rw [hs.level_eq hb hk]
  by_cases ht : ∃ i, r (e i) = t
  · obtain ⟨i,rfl⟩ := ht
    rw [graded e hp,ha _ hk,Submodule.map_span,padded_target ho hp hm hk]
  apply le_antisymm
  · rintro _ ⟨_,⟨⟨x,_,rfl⟩,_⟩,rfl⟩
    have he : piece K r t (pad e x) = 0 := by
      funext j
      rw [piece_apply]
      split
      · next h =>
        exact off_image e x j (fun ⟨i,hi⟩ => ht ⟨i,(congrArg r hi).trans h⟩)
      · rfl
    rw [he]
    exact zero_mem _
  · apply span_le.mpr
    rintro _ ⟨j,hj,hr,rfl⟩
    obtain ⟨i,rfl⟩ := ho.outside j (hk.trans_le hj)
    exact False.elim (ht ⟨i,hr⟩)

end
end Global366.SlotEnergy.Component.Join
open Global366.SlotEnergy.Component.Join
#print axioms padded_target
#print axioms transfer
