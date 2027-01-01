import AC21Kill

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

theorem reflect_surj (r : X →+ Y) (hr : Function.Surjective r) {J A : PY}
    (hj : Probe.tap b ≤ J) (ha : Probe.tap b ≤ A)
    (he : J.pull b (fun _ => r) ≤ A.pull b (fun _ => r)) : J ≤ A := by
  have eq : (J ⊔ A).cap b = A.cap b := by
    rw [← Probe.cap_pull_of_surjective (fun _ => r) _ (hj.trans le_sup_left)
      (Eventually.of_forall fun _ => hr),Probe.pull_sup,sup_eq_right.mpr he,
      Probe.cap_pull_of_surjective _ _ ha (Eventually.of_forall fun _ => hr)]
  have hh : A = J ⊔ A := Probe.eq_of_len_le le_sup_right (by
    simp only [Probe.cap,sub_left_inj] at eq
    exact eq.le)
  exact le_sup_left.trans_eq hh.symm

theorem meet_surj (r : X →+ Y) (hr : Function.Surjective r) {J A : PY}
    (hj : Probe.tap b ≤ J) (ha : Probe.tap b ≤ A) :
    J.pull b (fun _ => r) ⊓ A.pull b (fun _ => r) = (J ⊓ A).pull b (fun _ => r) := by
  have hl : (Probe.tap b : PY).pull b (fun _ => r) ≤
      J.pull b (fun _ => r) ⊓ A.pull b (fun _ => r) :=
    le_inf (Probe.pull_mono _ hj) (Probe.pull_mono _ ha)
  obtain ⟨V,hv,hj',he⟩ := Probe.exists_pull_interval _ _ _ hj hl inf_le_left
  have ha' := reflect_surj b r hr hv ha (he.le.trans inf_le_right)
  exact le_antisymm (he.ge.trans (Probe.pull_mono _ (le_inf hj' ha')))
    (le_inf (Probe.pull_mono _ inf_le_left) (Probe.pull_mono _ inf_le_right))

/-- A reading that factors through a reduction cannot see extra digits of
the input at the lower depth. This needs no complementary-factor splitting. -/
theorem meet_reduction (hd : d ∣ n) (J : Probe S I (fun _ => α → ModO E d))
    (hb : ∀ z ∈ I, temp z b ≤ temp z t) (hj : Probe.tap b ≤ J) :
    J.pull b (fun _ => coord α (red E hd)) ⊓ Probe.tap t =
      (J ⊓ Probe.tap t).pull b (fun _ => coord α (red E hd)) := by
  let R := coord α (red E hd)
  let M := J.pull b (fun _ => R)
  have kill : M.pull b (times (fun _ => Small) d) ≤ Probe.tap b := by
    refine Probe.le_iff.mpr fun _ x hx => World.has_pull.mpr ⟨hx,World.has_pull.mpr
      ⟨hx.post_tap (fun _ z => d • z),?_⟩⟩
    refine World.has_zero.congr (Eventually.of_forall fun i => funext fun w => funext fun j => ?_)
    exact ((Erdos366.Scalar.mod_kernel d hd _).mpr ⟨x i w j,rfl⟩).symm
  have hk := killed b t hd (M ⊓ Probe.tap t) hb inf_le_right
    ((Probe.pull_mono _ inf_le_left).trans kill)
  rw [← meet_surj b R (coord_onto _ _ (OAI.NumberTheory.Beal.Jets.surj_reduce hd)) hj
    (Probe.tap_mono hb)]
  exact le_antisymm (le_inf inf_le_left hk) (inf_le_inf_left _ (below _ hb))

end
end Erdos366.Prefix
