import PaceLevels
import PaceAway

/-! The ongoing and discharged levels of the two exact sequences.
They are computed in physical vector spaces, before choosing any
coordinates for the active spans. -/
namespace Global366.SlotEnergy.Component.Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {S C : Type} {n : ℕ} {p : S → Spec} {cl : S → C} {v w : State S n}
open Exterior Module Submodule
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def ongoing (up : Bool) (ι : W →ₗ[K] V) (π : V →ₗ[K] W)
    (A : Submodule K V) (B : Submodule K W) :=
  if up then A ⊔ B.map ι else A ⊓ B.comap π

def discharged (up : Bool) (ι : W →ₗ[K] V) (π : V →ₗ[K] W)
    (A : Submodule K V) (B : Submodule K W) :=
  if up then B ⊓ A.comap ι else B ⊔ A.map π

theorem fixed_up (ι : W →ₗ[K] V) (π : V →ₗ[K] W) (A : Submodule K V)
    (B : Submodule K W) (h : B = ⊥ ∨ A = ⊤) :
    ongoing true ι π A B = A ∧ discharged true ι π A B = B := by
  have hh : B.map ι ≤ A := by rcases h with h|h <;> simp [h]
  exact ⟨sup_eq_left.mpr hh,inf_eq_left.mpr (map_le_iff_le_comap.mp hh)⟩

theorem fixed_down (ι : W →ₗ[K] V) (π : V →ₗ[K] W) (A : Submodule K V)
    (B : Submodule K W) (h : A = ⊥ ∨ B = ⊤) :
    ongoing false ι π A B = A ∧ discharged false ι π A B = B := by
  have hh : A.map π ≤ B := by rcases h with h|h <;> simp [h]
  exact ⟨inf_eq_left.mpr (map_le_iff_le_comap.mp hh),sup_eq_left.mpr hh⟩

namespace Event
variable {e : Event C} {z : S}

theorem own_lists (r : e.Ready p cl v) (hz : cl z = e.who) :
    let b := e.output p n z
    e.auxIn p cl n z = restrictList (e.Selected p cl n) b ∧
    e.auxOut p cl v z = restrictList (e.Selected p cl n) (v z) ∧
    (∀ i, ¬ e.Selected p cl n i → b i = v z i) := by
  refine ⟨?_,?_,?_⟩
  · funext j
    simp [auxIn,offer,hz,restrictList]
  · funext j
    simp [residual r,hz,restrictList]
  · intro i hi
    rw [r.own z hz]
    exact Eq.symm (Classical.byContradiction fun he => hi ⟨z,hz,he⟩)

theorem own_flow (r : e.Ready p cl v) (hz : cl z = e.who)
    (a : Basis (Fin (n+1)) K V) (b : Basis (e.Aux p cl n) K W) (k : ℕ) :
    ongoing e.up (inc a b) (proj a b) (cut a (v z) k) (cut b (e.auxIn p cl n z) k) =
      cut a (e.advance p cl v z) k ∧
    discharged e.up (inc a b) (proj a b) (cut a (v z) k) (cut b (e.auxIn p cl n z) k) =
      cut b (e.auxOut p cl v z) k := by
  obtain ⟨hi,ho,hf⟩ := own_lists r hz
  rw [advance_own r hz,hi,ho]
  have hn := inside r hz
  cases hu : e.up
  · simp only [hu,Bool.false_eq_true,ite_false] at hn
    refine ⟨decrease_graph a b _ _ k hn hf,?_⟩
    simp only [discharged,Bool.false_eq_true,ite_false,map_proj]
    exact sup_eq_right.mpr (cut_mono b _ _ k (fun j => hn j.val))
  · simp only [hu,ite_true] at hn
    refine ⟨increase_image a b _ _ k hn hf,?_⟩
    simp only [discharged,ite_true,comap_inc]
    exact inf_eq_right.mpr (cut_mono b _ _ k (fun j => hn j.val))

end Event
end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms Event.own_flow
