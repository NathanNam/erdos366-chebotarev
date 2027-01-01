import BF79Price

namespace Erdos366.FreshGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {g : Angle} {J : Sector} {h d : ℝ}

def padded {F : Type} [Field F] {n : ℕ} (x : Bool × Fin n → F) :
    Fin (2*n) → F := fun i => Segre.coeff x i

theorem padding (T : Series u) (j : J ≤ g.all) (n : ℕ) (F : Type) [Field F] [Finite F] (h : ℝ) :
    Segre.outputs g n (Probe.mask J 0 (up h) : Probe T g.all (fun _ => F)) =
      (Probe.mask J 0 (up h) : Probe T g.all (fun _ => Fin (2*n) → F)).read (fun _ => padded) := by
  refine Read.ext fun W x hx => ?_
  have tt : ∀ᶠ _i : α in u, (Segre.env g n F).Typed g.all padded := .of_forall fun _ => Segre.typed _
  rw [Segre.sees_outputs, World.sees_read tt, and_iff_right hx, and_iff_right hx,
    World.has_mask_pi (X := fun (_ : Fin (2*n)) _ => F) j]
  constructor
  · intro e i
    by_cases hi : i.val < 2*n-1
    · exact e ⟨i,hi⟩
    · simp only [padded,Segre.coeff_of_ge _ (le_of_not_gt hi)]
      exact World.has_zero
  · exact fun e i => e ⟨i, by omega⟩

end
end Erdos366.FreshGate
