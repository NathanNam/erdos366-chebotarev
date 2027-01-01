import N64Source
import W19Change

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

variable {ι : Type} {u : Ultrafilter ι} {J : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {r : Type} [Fintype r] {p : Nat.Primes} {z : Tilt p} {n : ℕ}
variable {B : Coeff u (prism p).A X} {F : BProbe J I X}
variable {U W : Submodule (Trunc p z n) (r → (Trunc p z n))}
variable {a : ℝ} (H : Drop.Model B F z n a)

/-- One floor, sector and scale. The join imposes both families of
constraints on the same input. -/
theorem common_floor (hu : U.FG) (hw : W.FG) (b : Plane) :
    (moved H hu b ⊔ moved H hw b).cap b - (moved H hu b).cap b =
    BProbe.scale u I ((dlength p z n ((r → Trunc p z n) ⧸ (U ⊓ W)) -
      dlength p z n ((r → Trunc p z n) ⧸ U)) * a) := by
  rw [← (from_columns H hu b).intersection hw,moved_cap,moved_cap,← map_sub,sub_mul]

end
end Erdos366.FrameCost
