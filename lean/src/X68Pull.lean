import W68Source

namespace Erdos366.Scale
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

section
variable {ι : Type} {U : Ultrafilter ι} {S : Series U}
  {Y : ι → Type} [∀ i, CommRing (Y i)] [∀ i, Finite (Y i)]
  {R : Type} [CommRing R] (C : Coeff U R Y) {P : BProbe S I Y} {x y t : R}

theorem pair_le (hs : P.Stable) (ht : C.star t P = ⊥)
    (h : x ∈ Ideal.span ({y,t} : Set R)) : C.star x P ≤ C.star y P := by
  obtain ⟨c,e,hce⟩ := Ideal.mem_span_pair.mp h
  rw [← hce]
  refine (C.star_add (c*y) (e*t) P).trans (sup_le (C.star_anti hs (dvd_mul_left _ _)) ?_)
  rw [C.kill_dvd ht (dvd_mul_left _ _)]
  exact bot_le

end

variable (Z) (P : BProbe Z.series I (fun i => Over E (T Z L i)))

theorem literal_mul (m : ℕ) (y : 𝓞 E) :
    (P.pull (overLit Z E L)).pull (fun _ => AddMonoidHom.mulLeft (modO (p^L) y)) =
    ((action Z E L m).star (rightO v.resPrime y) P).pull (overLit Z E L) := by
  rw [Coeff.star,BProbe.pull_pull,BProbe.pull_pull]
  apply BProbe.pull_congr
  filter_upwards [integer_action Z E L m y] with i hi x
  change Over.literal (t_cast Z L i) (modO _ y * x) =
    (action Z E L m).rep (Algebra.TensorProduct.includeRight (R := ℤ) y) i * overLit Z E L i x
  rw [map_mul,hi]
  rfl

theorem precision (m : ℕ) : (action Z E L m).star ((p^L : ℕ) : (prism v.resPrime).R E) P = ⊥ := by
  apply Coeff.star_zero_of
  apply (GermRing.eq_zero (u := Z.U.toFilter) (X := fun i => Over E (T Z L i))
    (x := (action Z E L m).rep ((p^L : ℕ) : (prism v.resPrime).R E))).mp
  unfold action
  rw [represents,map_natCast]
  exact GermRing.cast_zero (fun i => by rw [← map_natCast Over.l,t_cast,map_zero])

end
end Erdos366.Scale
