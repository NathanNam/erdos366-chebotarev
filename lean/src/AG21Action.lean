import AG21Lists

namespace Erdos366.BlockFlag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
open Erdos366.Primary Erdos366.Fibres Erdos366.Depth
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {m k r : ℕ}

variable (π : Layout m k r) {Q n : ℕ} (hd : Q ∣ n)

/-- Read only the outer tuple, reduced to the requested modulus. -/
def readOuter (f : Fin k → ModO E Q) : (Fin r → ModO E n) →+ ModO E Q where
  toFun x := ∑ j, f j * Prefix.red E hd (x (right π j))
  map_zero' := by simp
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]

omit [NumberField E] in
theorem row_action (a : Fin k → 𝓞 E) :
    Prefix.row hd (pad π a) = readOuter π hd (fun j => modO Q (a j)) := by
  apply AddMonoidHom.ext
  intro x
  let f (i : Fin r) := modO Q (pad π a i) * Prefix.red E hd (x i)
  change (∑ i, f i) = ∑ j, modO Q (a j) * Prefix.red E hd (x (right π j))
  rw [← Equiv.sum_comp π f,Fintype.sum_sum_type]
  have hl (i : Fin m) : f (π (.inl i)) = 0 := by
    change modO Q (pad π a (left π i)) * _ = _
    rw [pad_outer π a i,map_zero,zero_mul]
  simp only [hl,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  change modO Q (pad π a (right π j)) * _ = _
  rw [pad,join_right]
  rfl

variable {ι : Type} {u : Ultrafilter ι} (S : Series u) (I : Sector)
    [NeZero n] [NeZero Q] (b : Plane) (w : Fin k → Plane)

def tapsAt (N : Mat k (ModO E Q)) (l : List (Fin k)) :
    Probe S I (fun _ => Fin r → ModO E n) :=
  l.foldr (fun j R => R ⊔ Prefix.known S I b (w j) (readOuter π hd (N j))) (Probe.tap b)

theorem taps_agree (M : Mat k (𝓞 E)) (l : List (Fin k)) :
    Prefix.forms S I b hd (outerRows π M) w l =
      tapsAt π hd S I b w (M.map (modO Q)) l := by
  have e : (fun j => Prefix.row hd (outerRows π M j)) =
      fun j => readOuter π hd ((M.map (modO Q)) j) :=
    funext fun j => row_action π hd (M j)
  exact congrArg (fun f : Fin k → (Fin r → ModO E n) →+ ModO E Q =>
    l.foldr (fun j R => R ⊔ Prefix.known S I b (w j) (f j)) (Probe.tap b)) e

end
end Erdos366.BlockFlag
