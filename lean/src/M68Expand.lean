import OAI.NumberTheory.Beal.JetBounds.Gate

namespace Erdos366.Gate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets

variable {ι : Type} {u : Ultrafilter ι} {S : Series u}
  {Y : ι → Type} [∀ i, CommRing (Y i)] [∀ i, Finite (Y i)]
  {R : Type} [CommRing R] (C : Coeff u R Y)
  {I J : Sector} {c : Cut} {Ω : World S} {x y : Ω.Val Y}
  {P : BProbe S I Y} {Q : BProbe S J Y} {T : BProbe S c.J Y}
  {α β : R} {j k : ℕ}

def scalar (Ω : World S) (a : R) : Ω.Val Y := fun i _ => C.rep a i

theorem split_input (a : R) (j : ℕ) (hx : Ω.Has (C.ker (a^j) P).raw x) :
    ∃ z e : Ω.Val Y, Ω.Has P.raw z ∧ Ω.Has (Probe.tap 0 : Probe S I _) e ∧
      (j = 0 → z = 0) ∧ ∀ᶠ i in u, x i = (z + scalar C Ω (a^j) * e) i := by
  by_cases hj : j = 0
  · subst j
    refine ⟨0,x,World.has_zero,hx.mono (BProbe.floor _),fun _ => rfl,?_⟩
    filter_upwards [C.one] with i hi
    funext w
    simp [scalar,hi]
  rw [C.has_ker] at hx
  obtain ⟨e,ht,hz⟩ := hx
  refine ⟨x - scalar C Ω (a^j) * e,e,hz,ht,fun h => (hj h).elim,?_⟩
  rw [sub_add_cancel]
  exact Eventually.of_forall fun _ => rfl

theorem correction (h : Ω.Supplies c (⊥ : BProbe S c.J Y) x) (a : R)
    (T : BProbe S c.J Y) : Ω.Supplies c (C.ker a T) (scalar C Ω a * x) := by
  have h' : Ω.Supplies c (C.star a (C.ker a T)) x := by rw [C.kill_ker]; exact h
  exact h'.image

omit [∀ i, Finite (Y i)] in
theorem expand (a : R) (j k : ℕ) {z w e d : Ω.Val Y}
    (hx : ∀ᶠ i in u, x i = (z + scalar C Ω (a^j) * e) i)
    (hy : ∀ᶠ i in u, y i = (w + scalar C Ω (a^k) * d) i) :
    ∀ᶠ i in u, (z*y + scalar C Ω (a^j)*(e*w) +
      scalar C Ω (a^(j+k))*(e*d)) i = (x*y) i := by
  filter_upwards [hx,hy,C.mul (a^j) (a^k)] with i hi hi' hm
  funext v
  simp only [Pi.add_apply,Pi.mul_apply,hi,hi',scalar,pow_add,hm]
  ring

end
end Erdos366.Gate
