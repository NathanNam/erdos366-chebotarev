import AC21Reduce

namespace Erdos366.Primary
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Prefix
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
variable {X Y D : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
  [Finite D] [AddCommGroup D]
  (b : Plane)
local notation "PX" => Probe S I (fun _ => X)
local notation "PY" => Probe S I (fun _ => Y)

theorem compose (f : D →+ X) (r : X →+ Y) (J : PY) :
    (J.pull b (fun _ => r)).pull b (fun _ => f) = J.pull b (fun _ => r.comp f) := by
  refine le_antisymm (Probe.le_iff.mpr fun W x hx => ?_) (Probe.le_iff.mpr fun W x hx => ?_)
  · obtain ⟨ht,hj⟩ := World.has_pull.mp hx
    exact World.has_pull.mpr ⟨ht,World.has_pull.mpr ⟨ht.post_tap (fun _ => f),hj⟩⟩
  · obtain ⟨ht,hj⟩ := World.has_pull.mp hx
    exact World.has_pull.mpr ⟨ht,(World.has_pull.mp hj).2⟩

theorem onto_eq (g : Y →+ Y) (hg : Function.Surjective g)
    (A : PY) (ha : Probe.tap b ≤ A) (h : A.pull b (fun _ => g) ≤ A) :
    A.pull b (fun _ => g) = A := by
  have eq := Probe.cap_pull_of_surjective (fun _ => g) A ha (Eventually.of_forall fun _ => hg)
  simp only [Probe.cap,sub_left_inj] at eq
  exact Probe.eq_of_len_le h eq.ge

/-- If restriction along i returns the smaller graph and r after i is onto,
the smaller graph captures exactly the part visible by reduction. -/
theorem reduce_meet (r : X →+ Y) (i : Y →+ X) (ho : Function.Surjective (r.comp i))
    (J A : PY) (G : PX) (hj : Probe.tap b ≤ J) (ha : Probe.tap b ≤ A)
    (hl : A.pull b (fun _ => r) ≤ G) (hu : G.pull b (fun _ => i) ≤ A) :
    J.pull b (fun _ => r) ⊓ G = (J ⊓ A).pull b (fun _ => r) := by
  have hg : Probe.tap b ≤ G := (Probe.tap_le_pull _ _ _).trans hl
  have hf : (Probe.tap b : PY).pull b (fun _ => r) ≤ J.pull b (fun _ => r) ⊓ G := by
    rw [Probe.pull_tap]
    exact le_inf (Probe.tap_le_pull _ _ _) hg
  obtain ⟨V,hv,hvj,he⟩ := Probe.exists_pull_interval _ _ _ hj hf inf_le_left
  have descend (B : PY) (hB : B.pull b (fun _ => r) ≤ G) :
      B.pull b (fun _ => r.comp i) ≤ A := by
    rw [← compose]
    exact (Probe.pull_mono _ hB).trans hu
  have hV := descend V (he.le.trans inf_le_right)
  have fixed := onto_eq b _ ho A ha (descend A hl)
  have hvA := reflect_surj b _ ho hv ha (hV.trans fixed.ge)
  exact le_antisymm (he.ge.trans (Probe.pull_mono _ (le_inf hvj hvA)))
    (le_inf (Probe.pull_mono _ inf_le_left) ((Probe.pull_mono _ inf_le_right).trans hl))

end
end Erdos366.Primary
