import PaceInvariant
import PaceTarget

/-! A schedule on a common V, all intermediate outgoing spaces,
and separation of conjugates in the one-mark application. -/
namespace Global366.SlotEnergy.Component.Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {S C : Type} {n : ℕ} {p : S → Spec} {cl : S → C} {v w : State S n}
open Module Exterior
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F : C → Basis (Fin (n+1)) K V)

theorem every_step (p : S → Spec) (cl : S → C) (d : Listing C)
    {J : ℕ} (hj : 0 < J) (he : Even n) {A B : List (Event C)} {e : Event C}
    (hs : schedule d n J J = A ++ e::B) (z : S) (k : ℕ) :
    let a := F (cl z)
    let b := e.standard K p cl n
    let ι := inc (F e.who) b
    let π := proj (F e.who) b
    let q := run p cl (start p n) A
    let M := evolve F p cl z k (if k ≤ (p z).base n then ⊤ else ⊥) A
    let N := cut b (e.auxIn p cl n z) k
    ongoing e.up ι π M N = cut a (e.advance p cl q z) k ∧
    discharged e.up ι π M N = cut b (e.auxOut p cl q z) k ∧
    (∀ j, e.auxOut p cl q z j =
      if cl z = e.who then q z j.val else e.exterior p n z) := by
  have r := ready p cl d hj he hs
  have hx := Event.flow F r z (e.standard K p cl n) k
  dsimp only
  rw [(prefix_levels F p cl d hj he hs z k).2]
  exact ⟨hx.1,hx.2,Event.residual r z⟩

open GainLink.Packet SymBlock Profile366
variable [NumberField K] [IsGalois ℚ K] {Z u c d : K}

theorem conjugate_outputs {J : ℕ} (hj : 0 < J) (he : Even n) (hn : 0 < n)
    (φ : K →+* ℂ) (hnr : notReal (φ Z) (φ u)) (hd : (1-u)*d-(Z-Z^2*u)*c=1)
    (order : Listing (Aut K)) (inside : Aut K → Prop)
    (hg : inside (base K)) (hh : inside (conjugator φ).symm) :
    let R := fun g => result hd order n J inside g ⟨2,by norm_num⟩ (2*n)
    (¬ R (base K) ≤ R (conjugator φ).symm) ∧
    (¬ R (conjugator φ).symm ≤ R (base K)) := by
  have h := differs φ (mark_differs φ hnr)
  refine ⟨different hj he hn hd order inside _ _ hg hh h,
    different hj he hn hd order inside _ _ hh hg ?_⟩
  intro h'
  exact h ((mul_comm _ _).trans (h'.symm.trans (mul_comm _ _)))

end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms every_step
#print axioms conjugate_outputs
