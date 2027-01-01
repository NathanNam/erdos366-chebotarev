import X19Literal
import X19Transport

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}

variable (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E] (n : ℕ)

/-- Expand all coordinates under the same integral basis. -/
def expand (m : ℕ) (i : Z.ι) :
    V (Fin m) (tensorRing E (T Z n)) i →+ V (Fin m × Over.Ix E) (T Z n) i where
  toFun := unpack
  map_zero' := funext fun k => map_zero (Over.proj k.2)
  map_add' y z := funext fun k => map_add (Over.proj k.2) (y k.1) (z k.1)

theorem expand_onto (m : ℕ) (i : Z.ι) : Function.Surjective (expand Z E n m i) := by
  intro y
  refine ⟨fun j => Over.equiv.symm (fun k => y (j,k)),?_⟩
  funext k
  exact congrFun (Over.equiv.apply_symm_apply (fun r => y (k.1,r))) k.2

/-- One S-coordinate maps to a block indexed by Fin 1 times the basis. -/
def single (i : Z.ι) :
    tensorRing E (T Z n) i →+ V (Fin 1 × Over.Ix E) (T Z n) i where
  toFun z j := Over.proj j.2 z
  map_zero' := funext fun j => map_zero (Over.proj j.2)
  map_add' y z := funext fun j => map_add (Over.proj j.2) y z

theorem single_onto (i : Z.ι) : Function.Surjective (single Z E n i) := by
  intro y
  refine ⟨Over.equiv.symm (fun k => y (0,k)),?_⟩
  funext j
  have h : j.1 = 0 := Subsingleton.elim _ _
  exact (congrFun (Over.equiv.apply_symm_apply (fun k => y (0,k))) j.2).trans
    (congrArg y (Prod.ext h.symm rfl))

theorem single_master {I : Sector} (P : BProbe Z.series I (T Z n)) :
    (copies (Fin 1 × Over.Ix E) P).pull (single Z E n) = multi Z E P := by
  refine BProbe.eq_semantic fun Ω y _ => ?_
  rw [BProbe.has_pull,has_multi]
  apply and_congr_right
  intro _
  change Ω.Has (Probe.pi (fun _ : Fin 1 × Over.Ix E => P.raw)) _ ↔ _
  rw [World.has_pi]
  exact ⟨fun h j => h (0,j),fun h j => h j.2⟩

end
end Erdos366.Diagonal
