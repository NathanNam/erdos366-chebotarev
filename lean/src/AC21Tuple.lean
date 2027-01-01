import AC21Coord
import AC21Iso
import AC21Switch
import AC21Mod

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

variable {b t}

/-- Actual finite tuples on m = P n. Neither P nor n need be units
and no restriction on the prime factors shared by them is imposed. -/
def tuple_interval (S : Series u) (E α : Type) [Field E] [NumberField E] [Finite α]
    (P n : ℕ) [NeZero P] [NeZero n] (hb : ∀ z ∈ I, temp z b ≤ temp z t) :
    Set.Icc (known S I b t (coord α (red E (dvd_mul_right P n))))
      (Probe.tap t : Probe S I (fun _ => α → ModO E (P*n))) ≃o
      Set.Icc (Probe.tap b) (Probe.tap t : Probe S I (fun _ => α → ModO E n)) :=
  interval S (coord_seq α (mod_sequence E P n)) hb

theorem tuple_last (hd : d ∣ n) (hb : ∀ z ∈ I, temp z b ≤ temp z t) :
    (known S I b t (coord α (red E (mul_dvd_mul_left P hd)))).pull b (fun _ => F) =
      known S I b t (coord α (red E hd)) :=
  tap_square b t _ _ _ (coord α (embed E P d)) hb (coord_inj _ _ (embed_injective E P d))
    (coord_square α _ _ (red_embed E P hd))

/-- Any reading at a common precision d, including the jet tuple.
The big modulus is reduced before reading. -/
theorem tuple_jet (P : ℕ) [NeZero P] (hd : d ∣ n) (J : Probe S I (fun _ => α → ModO E d)) :
    (J.pull b (fun _ => coord α (red E (dvd_mul_of_dvd_right hd P)))).pull b
      (fun _ => coord α (embed E P n)) =
      (J.pull b (fun _ => coord α (red E hd))).pull b (times (fun _ => Small) P) :=
  square b _ _ _ _ J (fun x => funext fun j =>
    (red_smul E P hd (x j)).trans (map_nsmul _ P (x j)).symm)

end
end Erdos366.Prefix
