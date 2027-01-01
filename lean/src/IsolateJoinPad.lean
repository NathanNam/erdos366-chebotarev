import FlagForm

namespace Global366.SlotEnergy.Component.Join
open Submodule GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K I J P Q : Type} [Field K]

/-- Include one cluster's coordinate space by zero extension. -/
def pad (e : I ↪ J) : (I → K) →ₗ[K] (J → K) where
  toFun x j := if h : ∃ i, e i = j then x h.choose else 0
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' a x := by
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply]
    split <;> simp

variable (e : I ↪ J)

theorem on_image (x : I → K) (i : I) : pad e x (e i) = x i := by
  change (if h : ∃ a, e a = e i then x h.choose else 0) = _
  have hi : ∃ a, e a = e i := ⟨i,rfl⟩
  rw [dite_eq_left hi,e.injective hi.choose_spec]

theorem off_image (x : I → K) (j : J) (h : j ∉ Set.range e) : pad e x j = 0 :=
  dite_eq_right h

theorem pad_injective : Function.Injective (pad (K:=K) e) := by
  intro x y he
  exact funext fun i => (on_image e x i).symm.trans ((congrFun he (e i)).trans (on_image e y i))

variable {p : I → ℕ} {r : J → ℕ}

def Preserves (p : I → ℕ) (r : J → ℕ) :=
  ∀ i j, p i ≤ p j ↔ r (e i) ≤ r (e j)

theorem ranks (h : Preserves e p r) (i j : I) : p i = p j ↔ r (e i) = r (e j) := by
  rw [le_antisymm_iff,h,h,le_antisymm_iff]

theorem filtered (h : Preserves e p r) (i : I) (x : I → K) :
    pad e x ∈ before K r (r (e i)+1) ↔ x ∈ before K p (p i+1) := by
  constructor
  · intro hx j hj
    rw [← on_image e x j]
    exact hx _ (lt_of_not_ge fun hle => (Nat.not_le_of_lt hj) ((h j i).mpr hle))
  · intro hx j hj
    by_cases hj' : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hj'
      rw [on_image]
      exact hx _ (lt_of_not_ge fun hle => (Nat.not_le_of_lt hj) ((h k i).mp hle))
    exact off_image e x j hj'

theorem project (h : Preserves e p r) (i : I) (x : I → K) :
    piece K r (r (e i)) (pad e x) = pad e (piece K p (p i) x) := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hj
    simp only [piece_apply,on_image,ranks e h]
  simp [piece_apply,off_image e _ _ hj]

theorem graded (h : Preserves e p r) (i : I) (U : Submodule K (I → K)) :
    Graded r (U.map (pad e)) (r (e i)) = (Graded p U (p i)).map (pad e) := by
  ext y
  constructor
  · rintro ⟨x,⟨⟨v,hv,rfl⟩,hx⟩,rfl⟩
    exact ⟨_,⟨v,⟨hv,(filtered e h i v).mp hx⟩,rfl⟩,(project e h i v).symm⟩
  · rintro ⟨x,⟨v,⟨hv,hx⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨⟨v,hv,rfl⟩,(filtered e h i v).mpr hx⟩,project e h i v⟩

end
end Global366.SlotEnergy.Component.Join
open Global366.SlotEnergy.Component.Join
#print axioms pad_injective
#print axioms graded
