import W68Represent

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

variable (Z) (G : Fontaine.Branch v.resPrime E)
variable {φ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i}

def projected (L : ℕ) : OC v.resPrime →+* GermRing Z.U.toFilter (Out Z L) :=
  (GermRing.map (fun _ => Red.mk (v.resPrime.val^L))).comp (intoGerm Z)

theorem projected_apply (L : ℕ) (x : OC v.resPrime) :
    projected Z L x = GermRing.mk _ (fun i => Red.mk _ (Z.sec x i)) :=
  GermRing.map_mk _ _

def imageHom (L : ℕ) : ModO E (v.resPrime.val^L) →+* GermRing Z.U.toFilter (Out Z L) :=
  ModO.lift ((projected Z L).comp ((Fontaine.restriction G).codRestrict _
    (Fontaine.branch_norm G))) (GermRing.cast_zero (fun _ => Red.cast_self))

def Label (L : ℕ) (q : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i) : Prop :=
  (∀ x, GermRing.mk _ (fun i => q i x) = imageHom Z G L x) ∧
    ∀ᶠ i in Z.U, ∃ g : ModO E (v.resPrime.val^L) →+* Out Z L i, q i = g.toAddMonoidHom

theorem exists_label (L : ℕ) : ∃ q, Label Z G L q :=
  realize _ (imageHom Z G L)

variable {Z G}

theorem label_event (h : Label Z G L φ) (y : 𝓞 E) :
    ∀ᶠ i in Z.U, φ i (modO (v.resPrime.val^L) y) = Red.mk _ (Z.sec (G y) i) := by
  apply GermRing.eq.mp
  rw [h.1,imageHom,ModO.lift_modO,RingHom.comp_apply,projected_apply]
  rfl

theorem label_nat (h : Label Z G L φ) (t : ℕ) :
    ∀ᶠ i in Z.U, φ i (t : ModO E (v.resPrime.val^L)) = ↑t := by
  filter_upwards [h.2] with i hi
  obtain ⟨ψ,hψ⟩ := hi
  rw [hψ]
  exact map_natCast ψ t

theorem label_unique (h : Label Z G L φ)
    {ψ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i} (h' : Label Z G L ψ) :
    ∀ᶠ i in Z.U, ∀ t, φ i t = ψ i t :=
  eventually_all.mpr fun t => GermRing.eq.mp ((h.1 t).trans (h'.1 t).symm)

end
end Erdos366.First
