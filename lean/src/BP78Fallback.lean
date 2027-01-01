import BP78Energy
import BP78Lift

namespace Erdos366.CollisionGate
open NumberField Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {E V : Type} [Field E] [NumberField E] [Fintype V] {p b r : ℕ} [Fact p.Prime]

theorem fill_first {F : Type} [Field F] (hr : r ≤ b) (g : Seed F b) (t : Fin r → F) :
    ∃ x, readRow hr g x = t := by
  let y : Fin b → F := fun i => if e : i.val < r then t ⟨i.val,e⟩ else 0
  refine ⟨(action F b g).symm y,?_⟩
  rw [readRow,← action_apply,LinearEquiv.apply_symm_apply]
  funext i
  simp [first,y]

theorem raise_vector (φ : V → 𝓞 E →+* ZMod p) (h : Separated φ)
    (z : V → Fin b → ZMod p) :
    ∃ x, reduced φ x = z ∧ box p x := by
  choose x r _ hx using fun i : Fin b =>
    small_lift φ h (fun v => z v i) 1 Nat.one_pos (Nat.coprime_one_left p) 0
  refine ⟨x,funext fun v => funext fun i => r i v,?_⟩
  intro i σ
  simpa only [one_mul] using hx i σ

theorem fallback {φ : V → 𝓞 E →+* ZMod p} (h : Separated φ)
    {A : ℕ} {g : V → Seed (ZMod p) b} {M : Matrix (Fin b) (Fin b) (𝓞 E)}
    (lift : Realizes φ A g M) (hr : r ≤ b) (t : V → Fin r → ZMod p) :
    ∃ x, onLetters φ hr M x = t ∧ box p x ∧ energy x ≤ boxCost E b p := by
  choose z hz using fun v => fill_first hr (g v) (t v)
  obtain ⟨x,eq,hx⟩ := raise_vector φ h z
  refine ⟨x,?_,hx,box_cost hx⟩
  rw [read_lift lift,eq]
  exact funext hz

end
end Erdos366.CollisionGate
