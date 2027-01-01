import AC21Meet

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

theorem price (b : Plane) (J A : PX) :
    (J ⊓ A).cap b = J.cap b - ((J ⊔ A).cap b - A.cap b) := by
  have hp := Probe.len_sup_add_len_inf J A
  simp only [Probe.cap,sub_sub_sub_cancel_right]
  rw [eq_sub_iff_add_eq'.mpr hp]
  abel

variable {b t f r} (h : Sequence f r) (hb : ∀ z ∈ I, temp z b ≤ temp z t)
  {M A T : Probe S I (fun _ => X)} (hm : M ≤ Probe.tap t) (ha : A ≤ Probe.tap t)
  (ht : T ≤ Probe.tap t)

include h hb hm ha in
theorem pair_price :
    (pair (known S I b t r) M A).cap b - (known S I b t r).cap b =
      (M.pull b (fun _ => f)).cap b -
      ((M.pull b (fun _ => f) ⊔ A.pull b (fun _ => f)).cap b -
        (A.pull b (fun _ => f)).cap b) := by
  rw [residual h hb (pair_above _ _ _) (pair_below hb hm _),remove_pair h hb hm ha,price]

include h hb hm ha ht in
theorem remove_cost
    (hl : M.pull b (fun _ => f) ⊓ A.pull b (fun _ => f) ≤ T.pull b (fun _ => f)) :
    (triple (known S I b t r) M A T).cap b - (known S I b t r).cap b =
      (M.pull b (fun _ => f)).cap b -
      ((M.pull b (fun _ => f) ⊔ A.pull b (fun _ => f)).cap b -
        (A.pull b (fun _ => f)).cap b) := by
  rw [(last_iff h hb hm ha ht).mpr hl,pair_price h hb hm ha]

include hb in
/-- A pulled probe killed by a map onto the kernel of a residue
is already known at that residue. Injectivity is unnecessary here. -/
theorem prefix_of_killed (hr : Function.Surjective r)
    (hk : ∀ y, r y = 0 → ∃ x, f x = y) (hz : ∀ x, r (f x) = 0)
    (hj : M ≤ Probe.tap t) (he : M.pull b (fun _ => f) ≤ Probe.tap b) :
    M ≤ known S I b t r := by
  unfold known
  rw [← kernel_tap b t f r hb hr hk hz]
  exact (Probe.le_transfer_iff _ _ _ (a := b) le_rfl).mpr ⟨hj,he⟩

end
end Erdos366.Prefix
