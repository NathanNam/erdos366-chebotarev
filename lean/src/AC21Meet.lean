import AC21Iso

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

variable {b t f r}
  (h : Sequence f r) (hb : ∀ z ∈ I, temp z b ≤ temp z t)

def pair (B M A : PX) := (B ⊔ M) ⊓ (B ⊔ A)
def triple (B M A T : PX) := pair B M A ⊓ (B ⊔ T)

variable {M A T : Probe S I (fun _ => X)} (hm : M ≤ Probe.tap t) (ha : A ≤ Probe.tap t) (ht : T ≤ Probe.tap t)

theorem pair_above (B M A : PX) : B ≤ pair B M A :=
  le_inf le_sup_left le_sup_left

include hb hm in
theorem pair_below {r : X →+ Y} (A : PX) :
    pair (known S I b t r) M A ≤ Probe.tap t :=
  inf_le_of_left_le (sup_le (below r hb) hm)

include h in
theorem pull_join (M : PX) :
    (known S I b t r ⊔ M).pull b (fun _ => f) = M.pull b (fun _ => f) := by
  unfold known
  rw [Probe.pull_sup,residue_pull b t f r h.zero,sup_eq_right.mpr (Probe.tap_le_pull _ _ _)]

include h hb hm ha in
theorem remove_pair :
    (pair (known S I b t r) M A).pull b (fun _ => f) =
      M.pull b (fun _ => f) ⊓ A.pull b (fun _ => f) := by
  unfold pair
  rw [pull_meet h hb le_sup_left (sup_le (below r hb) hm)
    le_sup_left (sup_le (below r hb) ha), pull_join h, pull_join h]

include h hb hm ha ht in
theorem remove_prefix :
    (triple (known S I b t r) M A T).pull b (fun _ => f) =
      M.pull b (fun _ => f) ⊓ A.pull b (fun _ => f) ⊓ T.pull b (fun _ => f) := by
  unfold triple
  rw [pull_meet h hb (pair_above _ _ _) (pair_below hb hm _)
    le_sup_left (sup_le (below r hb) ht), remove_pair h hb hm ha, pull_join h]

include h hb hm ha ht in
theorem last_iff :
    triple (known S I b t r) M A T = pair (known S I b t r) M A ↔
      M.pull b (fun _ => f) ⊓ A.pull b (fun _ => f) ≤ T.pull b (fun _ => f) := by
  unfold triple
  rw [inf_eq_left,← reflects h hb (pair_above _ _ _) (pair_below hb hm A)
    le_sup_left (sup_le (below r hb) ht),remove_pair h hb hm ha,pull_join h]

end
end Erdos366.Prefix
