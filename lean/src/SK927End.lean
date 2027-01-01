import SK920End
import SK751End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset Sensor WindowPrice Erdos366.Chain Erdos366.Noise Erdos366.Register
open scoped BigOperators
variable {D Y : Type} [Fintype D] {n : ℕ}
local notation "U" => Column911 D n
local notation "A₀" => Simplex901 D n → Y
set_option maxHeartbeats 4500000
set_option maxRecDepth 27000

def sample927 (v : Y → D → ℂ) (k : Fin (n+1)) (a : A₀) (c : U) :=
  if c.2.val c.1 < n-k.val then 0 else v (a (place911 c k.val)) c.1

theorem zero927 (v : Y → D → ℂ) (k : Fin (n+1)) (a : A₀) (c : Missing917 D k) :
    sample927 v k a c.val = 0 := ite_eq_left c.property

theorem copy927 (v : Y → D → ℂ) (k : Fin (n+1)) (z : Shell901 D k.val) (i : D) (a : A₀) :
    sample927 v k a (column917 k z i) = v (a (lift917 k z)) i := by
  have h : place911 (column917 k z i) k.val = lift917 k z := Subtype.ext (recover917 k z i)
  rw [sample927,ite_eq_right (not_lt.mpr (live917 k z i)),h]
  rfl

variable [Fintype Y] [Nonempty Y]

theorem moment927 (f : Y → ℂ) (z : Simplex901 D n) :
    rmean (fun a : A₀ => ‖f (a z)‖^2) = rmean (fun y => ‖f y‖^2) := by
  have he := expect_pi_eval (X:=fun _ : Simplex901 D n => Y) z (fun y => ‖f y‖^2)
  simpa only [expect_eq_sum_div_card,div_eq_inv_mul,Finset.card_univ,rmean] using he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sample927
#print axioms Erdos366.Skeleton.Neutral.zero927
#print axioms Erdos366.Skeleton.Neutral.copy927
#print axioms Erdos366.Skeleton.Neutral.moment927
