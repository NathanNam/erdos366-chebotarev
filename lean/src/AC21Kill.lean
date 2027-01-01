import AC21Cost
import AC21Tuple

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
  {X Y D : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
  [Finite D] [AddCommGroup D]
  (b t : Plane) (f : D →+ X) (r : X →+ Y)
local notation "Obs" => Probe S I
local notation "PX" => Probe S I (fun _ => X)
local notation "PD" => Probe S I (fun _ => D)
local notation "PY" => Probe S I (fun _ => Y)

open NumberField Erdos366.Diagonal
variable {E : Type} [Field E] [NumberField E] {P d n : ℕ} [NeZero P] [NeZero n] [NeZero d]
  {α : Type} [Finite α]
local notation "F" => coord α (embed E P n)
local notation "Big" => (α → ModO E (P*n))
local notation "Small" => (α → ModO E n)
local notation "BigP" => Probe S I (fun _ => Big)
local notation "SmallP" => Probe S I (fun _ => Small)
local notation "Res" => coord α (red E (dvd_mul_right P n))

open OAI.NumberTheory.Beal.Jets

theorem killed (hd : d ∣ n) (J : SmallP) (hb : ∀ z ∈ I, temp z b ≤ temp z t)
    (hj : J ≤ Probe.tap t) (he : J.pull b (times (fun _ => Small) d) ≤ Probe.tap b) :
    J ≤ known S I b t (coord α (red E hd)) := by
  refine prefix_of_killed (f := d • AddMonoidHom.id Small) hb
    (coord_onto _ _ (surj_reduce hd)) ?_ ?_ hj he
  · intro y hy
    choose x hx using fun j => (Erdos366.Scalar.mod_kernel d hd (y j)).mp (congrFun hy j)
    exact ⟨x,funext hx⟩
  · exact fun x => funext fun j => (Erdos366.Scalar.mod_kernel d hd _).mpr ⟨x j,rfl⟩

/-- A single digit bound at the smaller depth suffices simultaneously
for the scaled reading and every choice of the second reading below t. -/
theorem digits (P : ℕ) (hd : d ∣ n) (J A : SmallP) (hb : ∀ z ∈ I, temp z b ≤ temp z t)
    (hs : J.pull b (times (fun _ => Small) P) ≤ J) (ha : A ≤ Probe.tap t)
    (he : (J ⊓ Probe.tap t).pull b (times (fun _ => Small) d) ≤ Probe.tap b) :
    J.pull b (times (fun _ => Small) P) ⊓ A ≤ known S I b t (coord α (red E hd)) :=
  (inf_le_inf hs ha).trans (killed b t hd _ hb inf_le_right he)

end
end Erdos366.Prefix
