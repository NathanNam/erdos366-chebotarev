import U68Entry

namespace Erdos366.Product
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

variable {Y : Type} [Finite Y] [Nonempty Y]

/-- Equal-sized fibers, with no numerical choice of representatives. -/
def Uniform (q : D → Y) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ y, Nat.card {x // q x = y} = N

theorem uniform_id (D : Type) : Uniform (id : D → D) := by
  refine ⟨1,one_pos,fun y => ?_⟩
  let e : {x : D // id x = y} ≃ Unit :=
    ⟨fun _ => (),fun _ => ⟨y,rfl⟩,fun x => Subtype.ext x.2.symm,fun _ => rfl⟩
  exact (Nat.card_congr e).trans (by simp)

omit [Nonempty D] [Finite Y] [Nonempty Y] in
theorem split_fiber {q : D → Y} (h : Uniform q) :
    ∃ N : ℕ, 0 < N ∧ ∃ e : D ≃ Y × Fin N, ∀ x, (e x).1 = q x := by
  obtain ⟨N,hN,hn⟩ := h
  let e : ∀ y, {x // q x = y} ≃ Fin N := fun y => Finite.equivFinOfCardEq (hn y)
  refine ⟨N,hN,((Equiv.sigmaFiberEquiv q).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaEquivProd Y (Fin N)),fun _ => rfl⟩

/-- The unobserved part of a constant-size fiber adds no cost. -/
theorem fiber_cost (Z : ScaledModel v κ) (I : Sector) {q : D → Y} (hq : Uniform q)
    {t : ℝ} (ht : 0 ≤ t) :
    (Read.tap (up t) (fun _ => q) : Read Z.series (fun _ => Env.atom I D)).cost =
      Asymptotic.const Z.U (I.mass * t * Real.log (Nat.card Y)) := by
  obtain ⟨N,hN,e,he⟩ := split_fiber hq
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let A := (Env.atom I Y).prod (Env.atom I (Fin N))
  have iso : ∀ᶠ _i : Z.ι in Z.U, (Env.atom I D).IsIso A e := by
    refine Eventually.of_forall fun i J x y => ?_
    simp only [A,Env.atom_rel,Env.prod_rel]
    exact ⟨fun h => ⟨fun l => congrArg (fun z => (e z).1) (h l),
      fun l => congrArg (fun z => (e z).2) (h l)⟩,
      fun h l => e.injective (Prod.ext (h.1 l) (h.2 l))⟩
  let R : Read Z.series (fun _ => Env.atom I Y) := Read.tap (up t) (fun _ => id)
  have er : R.left (fun _ => Env.atom I (Fin N)) =
      (Read.tap (up t) (fun _ => Prod.fst) : Read Z.series (fun _ => A)) :=
    Read.comap_tap (Eventually.of_forall fun _ => Env.local_fst) _ _
  have hh := Read.cost_comap (f := fun _ => e) (A := fun _ => A)
    (B := fun _ => Env.atom I D) iso (R.left fun _ => Env.atom I (Fin N))
  rw [Read.cost_left,er,Read.comap_tap (iso.mono fun _ h => h.local)] at hh
  simp only [he] at hh
  rw [hh]
  unfold R
  rw [Read.cost_tap_atom,Asymptotic.mk_const]
  simp only [temp_up,max_eq_left ht,Sector.width_const]

end
end Erdos366.Product
