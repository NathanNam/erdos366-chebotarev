import AA19End

namespace Erdos366.Scalar
noncomputable section
set_option autoImplicit false
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Diagonal OAI.NumberTheory.Beal.Cone
variable {ι : Type} {u : Ultrafilter ι} {S : Series u} {I : Sector}
  {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
  [∀ i, Finite (Y i)] [∀ i, CommRing (Y i)]

/-- On probes, multiplication commutes with any additive change of input.
The inner floor on each side follows from the common outer floor. -/
theorem times_natural (b : Plane) (P : ℕ) (J : Probe S I Y) (f : ∀ i, X i →+ Y i) :
    (J.pull b f).pull b (times X P) = (J.pull b (times Y P)).pull b f := by
  have same (W : World S) (x : W.Val X) :
      W.Has ((J.pull b f).pull b (times X P)) x ↔
        W.Has ((J.pull b (times Y P)).pull b f) x := by
    rw [World.has_pull,World.has_pull,World.has_pull,World.has_pull]
    refine and_congr_right fun hx => ?_
    rw [and_iff_right (BProbe.tap_map hx (fun i z => times X P i z)),
      and_iff_right (BProbe.tap_map hx (fun i z => f i z))]
    apply iff_of_eq
    apply congrArg (W.Has J)
    funext i w
    exact map_nsmul (f i) P (x i w)
  exact le_antisymm (Probe.le_iff.mpr fun W x => (same W x).mpr)
    (Probe.le_iff.mpr fun W x => (same W x).mp)

theorem times_cap (b : Plane) (P : ℕ) (J : Probe S I Y) (f : ∀ i, X i →+ Y i)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    ((J.pull b f).pull b (times X P)).cap b = (J.pull b (times Y P)).cap b := by
  rw [times_natural]
  exact Probe.cap_pull_of_surjective _ _ (Probe.tap_le_pull _ _ _) hf

theorem times_one (b : Plane) (J : Probe S I Y) (hJ : Probe.tap b ≤ J) :
    J.pull b (times Y 1) = J := by
  refine le_antisymm (Probe.le_iff.mpr fun W x hx => World.has_pull.mpr ⟨hx.mono hJ,?_⟩)
    (Probe.le_iff.mpr fun W x hx => ?_)
  · simpa only [times,one_smul,AddMonoidHom.id_apply] using hx
  · simpa only [times,one_smul,AddMonoidHom.id_apply] using (World.has_pull.mp hx).2

end
end Erdos366.Scalar
