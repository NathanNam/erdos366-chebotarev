import W68Window

namespace Erdos366.First
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

/-- A homomorphism from a finite ring to the germ ring has genuine
ring-homomorphic representatives on a large set. Outside it we use the
zero additive map, since a unital homomorphism need not exist there. -/
theorem realize {ι A : Type} [CommRing A] [Finite A] {B : ι → Type}
    [∀ i, CommRing (B i)] (u : Filter ι) (c : A →+* GermRing u B) :
    ∃ q : ∀ i, A →+ B i, (∀ x, GermRing.mk u (fun i => q i x) = c x) ∧
      ∀ᶠ i in u, ∃ g : A →+* B i, q i = g.toAddMonoidHom := by
  classical
  choose r hr using fun x => GermRing.surj u (c x)
  have hz : ∀ᶠ i in u, r 0 i = 0 := GermRing.eq_zero.mp ((hr 0).trans (map_zero c))
  have ho : ∀ᶠ i in u, r 1 i = 1 :=
    GermRing.eq (y := 1) |>.mp (by rw [hr,map_one,map_one])
  have ha : ∀ᶠ i in u, ∀ x y, r (x+y) i = r x i + r y i := by
    simp only [eventually_all]
    exact fun x y => (GermRing.eq (y := r x + r y)).mp (by rw [hr,map_add,map_add,hr,hr])
  have hm : ∀ᶠ i in u, ∀ x y, r (x*y) i = r x i * r y i := by
    simp only [eventually_all]
    exact fun x y => (GermRing.eq (y := r x * r y)).mp (by rw [hr,map_mul,map_mul,hr,hr])
  let good (i : ι) := ∃ g : A →+* B i, ∀ x, g x = r x i
  have h : ∀ᶠ i in u, good i := by
    filter_upwards [hz,ho,ha,hm] with i zi oi ai mi
    exact ⟨{toFun := fun x => r x i, map_zero' := zi, map_one' := oi, map_add' := ai, map_mul' := mi},fun _ => rfl⟩
  refine ⟨fun i => if hi : good i then hi.choose.toAddMonoidHom else 0,?_,?_⟩
  · intro x
    refine (GermRing.eq.mpr ?_).trans (hr x)
    filter_upwards [h] with i hi
    rw [dite_eq_left hi]
    exact hi.choose_spec x
  · filter_upwards [h] with i hi
    exact ⟨hi.choose,dite_eq_left hi⟩

end
end Erdos366.First
