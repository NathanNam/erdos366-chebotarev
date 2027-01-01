import IsolateJoinPad

namespace Global366.SlotEnergy.Component.Join
open Submodule GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K I J P Q : Type} [Field K]

/-- At this slot, all positive global orders come from a single embedding. -/
structure Supported (f : P ↪ Q) (q : P → ℕ) (s : Q → ℕ) : Prop where
  inside : ∀ i, s (f i) = q i
  outside : ∀ j, 0 < s j → j ∈ Set.range f

variable {e : I ↪ J} {f : P ↪ Q} {q : P → ℕ} {s : Q → ℕ}
  {A : P → I → K} {B : Q → J → K}
  (hs : Supported f q s) (hb : ∀ i, 0 < q i → B (f i) = pad e (A i))

namespace Supported

include hs in
theorem equiv_active {k : ℕ} (hk : 0 < k) :
    ∃ z : {i // k ≤ q i} ≃ {j // k ≤ s j}, ∀ i, (z i).val = f i.val := by
  let m : {i // k ≤ q i} → {j // k ≤ s j} :=
    fun i => ⟨f i.val,by rw [hs.inside]; exact i.property⟩
  have hm : Function.Bijective m := by
    constructor
    · intro i j hij
      exact Subtype.ext (f.injective (congrArg Subtype.val hij))
    · rintro ⟨j,hj⟩
      obtain ⟨i,rfl⟩ := hs.outside j (hk.trans_le hj)
      rw [hs.inside] at hj
      exact ⟨⟨i,hj⟩,rfl⟩
  exact ⟨Equiv.ofBijective m hm,fun _ => rfl⟩

include hs hb in
theorem independent {k : ℕ} (hk : 0 < k) (ha : LinearIndependent K (atLevel q A k)) :
    LinearIndependent K (atLevel s B k) := by
  obtain ⟨z,hz⟩ := hs.equiv_active hk
  have h := (ha.map' (pad e) (LinearMap.ker_eq_bot.mpr (pad_injective e))).comp
    z.symm z.symm.injective
  have he : atLevel s B k = pad e ∘ atLevel q A k ∘ z.symm := by
    funext j
    obtain ⟨i,rfl⟩ := z.surjective j
    simp only [Function.comp_apply,z.symm_apply_apply,atLevel,hz]
    exact hb _ (hk.trans_le i.property)
  rw [he]
  exact h

include hs hb in
theorem level_eq {k : ℕ} (hk : 0 < k) :
    level K B s k = (level K A q k).map (pad e) := by
  rw [level,level,Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨i,rfl⟩ := hs.outside j (hk.trans_le hj)
    rw [hs.inside] at hj
    exact ⟨_,⟨⟨i,hj⟩,rfl⟩,(hb i (hk.trans_le hj)).symm⟩
  · rintro ⟨_,⟨⟨i,hi⟩,rfl⟩,rfl⟩
    exact ⟨⟨f i,by rw [hs.inside]; exact hi⟩,hb i (hk.trans_le hi)⟩
end Supported

end
end Global366.SlotEnergy.Component.Join
open Global366.SlotEnergy.Component.Join
#print axioms Supported.equiv_active
#print axioms Supported.independent
#print axioms Supported.level_eq
