import M68Expand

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

/-- Combine the two one-sided estimates. The hypotheses disappear on a zero-order side. -/
theorem combine (a : R) (j k : ℕ) (hi : I ≤ c.I) (hj : J ≤ c.I)
    (hs : T.Stable)
    (hl : 0 < j → ∀ z y : Ω.Val Y, Ω.Has P.raw z →
      Ω.Has (Probe.tap 0 : Probe S J _) y → Ω.Supplies c T (z*y))
    (hr : 0 < k → ∀ e w : Ω.Val Y, Ω.Has (Probe.tap 0 : Probe S I _) e →
      Ω.Has Q.raw w → Ω.Supplies c T (e*w))
    (hx : Ω.Has (C.ker (a^j) P).raw x) (hy : Ω.Has (C.ker (a^k) Q).raw y) :
    Ω.Supplies c (C.ker (a^(j+k)) T) (x*y) := by
  obtain ⟨z,e,hz,he,hz0,ex⟩ := split_input C a j hx
  obtain ⟨w,d,hw,hd,hw0,ey⟩ := split_input C a k hy
  have h₁ : Ω.Supplies c T (z*y) := by
    rcases Nat.eq_zero_or_pos j with h|h
    · rw [hz0 h, zero_mul]
      exact World.has_zero
    exact hl h _ _ hz (hy.mono (BProbe.floor _))
  have h₂ : Ω.Supplies c T (e*w) := by
    rcases Nat.eq_zero_or_pos k with h|h
    · rw [hw0 h, mul_zero]
      exact World.has_zero
    exact hr h _ _ he hw
  have h₃ : Ω.Supplies c T (scalar C Ω (a^j) * (e*w)) :=
    h₂.mul_const hs (C.rep (a^j))
  have h₄ := correction C (World.supplies_bot_mul (c := c) hi hj he hd) (a^(j+k)) T
  exact (((h₁.add h₃).mono (C.ker_le _ T)).add h₄).congr (expand C a j k ex ey)

end
end Erdos366.Gate
