import W19Fold
import W19Matrices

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
variable {p : Nat.Primes} {z : Tilt p} {n : ℕ}
variable {B : Coeff u (prism p).A X} {G : BProbe J I X}
variable {a : ℝ} (H : Drop.Model B G z n a)
variable {E : Type} [Field E] [NumberField E] {m : ℕ}

theorem tap_pull (F : Coordinates p E m) (t : Fin m → Tilt p) (b : Plane) :
    matrixCut H (tapMatrix F t) b =
      (matrixCut H (tapMatrix (LinearEquiv.refl _ _ : Coordinates p E m) t) b).pull b
        (actM B (flatten (integral p E m) (integral p E m) F.symm.toLinearMap)) := by
  unfold matrixCut
  rw [(from_columns H _ b).pull]
  apply moved_congr
  let e := integral p E m
  let T (f : Module.End ((prism p).R E) (Col ((prism p).R E) m)) :=
    redMatrix p z n (flatten e e f)
  have act (f : Module.End ((prism p).R E) (Col ((prism p).R E) m))
      (v : Col ((prism p).R E) m) :
      T f (red p z n _ (e v)) = red p z n _ (e (f v)) := by
    unfold T
    rw [← red_mulVec,flatten_apply]
  have hinv : Function.LeftInverse (T F.toLinearMap) (T F.symm.toLinearMap) := by
    intro y
    obtain ⟨w,rfl⟩ := red_onto y
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [act,act]
    simp
  have comp (y) : T F.symm.toLinearMap (T (inputMap F t) y) =
      T (inputMap (LinearEquiv.refl _ _ : Coordinates p E m) t) y := by
    obtain ⟨w,rfl⟩ := red_onto y
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [act,act,act]
    simp [inputMap]
  apply Submodule.ext
  intro y
  rw [Submodule.mem_comap]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v,(comp v).symm⟩
  · rintro ⟨v,hv⟩
    exact ⟨v,hinv.injective ((comp v).trans hv)⟩

end
end Erdos366.FrameCost
