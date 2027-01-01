import X19Rect
import X19Expand
import W19Source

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

variable (Z : ScaledModel v κ) {E : Type} [Field E] [NumberField E] (n d : ℕ)

variable {m : ℕ}

/-- The flag acts in the forward direction on the tensor inputs. -/
def forward (F : Coordinates v.resPrime E m) :=
  actM (action Z E n d) (LinearMap.toMatrix' F.symm.toLinearMap)

theorem forward_expand (F : Coordinates v.resPrime E m) :
    ∀ᶠ i in Z.U, ∀ y,
      actM (chooseRep (ordinary Z n d))
        (flatten (integral v.resPrime E m) (integral v.resPrime E m) F.symm.toLinearMap)
        i (expand Z E n m i y) = expand Z E n m i (forward Z n d F i y) :=
  rectangular_action Z n d (LinearMap.toMatrix' F.symm.toLinearMap) F.symm.toLinearMap
    (fun y => (LinearMap.toMatrix'_mulVec F.symm.toLinearMap y).symm)

def readRow (a : Fin m → (prism v.resPrime).R E) (i : Z.ι) :
    V (Fin m) (tensorRing E (T Z n)) i →+ tensorRing E (T Z n) i where
  toFun y := ∑ j, (action Z E n d).rep (a j) i * y j
  map_zero' := by simp
  map_add' y z := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

def scaledRead (P : ℕ) (a : Fin m → (prism v.resPrime).R E) (i : Z.ι) :=
  P • readRow Z n d a i

theorem read_weight (P : ℕ) (a : Fin m → (prism v.resPrime).R E) :
    ∀ᶠ i in Z.U, ∀ y : V (Fin m) (tensorRing E (T Z n)) i,
      ∑ j, (action Z E n d).rep ((P : (prism v.resPrime).R E) * a j) i * y j =
        scaledRead Z n d P a i y := by
  let C := action Z E n d
  have hcast : ∀ᶠ i in Z.U, C.rep (P : (prism v.resPrime).R E) i =
      (P : tensorRing E (T Z n) i) := by
    simpa using rep_integer C (P:ℤ)
  filter_upwards [hcast,eventually_all.mpr (fun j => C.mul (P:_) (a j))] with i hp hm y
  change ∑ j, C.rep ((P:_) * a j) i * y j =
    P • (∑ j, C.rep (a j) i * y j)
  rw [nsmul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hm j,hp,mul_assoc]

end
end Erdos366.Diagonal
