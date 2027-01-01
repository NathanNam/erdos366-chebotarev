import X68Source

namespace Erdos366.Gate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone

variable {ι : Type} {U : Ultrafilter ι} {S : Series U}

/-- A high-enough fragment exists, and every typed fragment at that
height supplies the same focused probe on the output sector. -/
theorem deliver {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {C : Cut} {a : Plane} {P : Probe S C.J X} {Ω : World S} {x : Ω.Val X}
    (hf : Probe.tap a ≤ P) (h : Ω.Has (P.focus C.I a) x) (b : Plane)
    (hb : P ≤ Probe.tap b) :
    (∃ y : Ω.Val X, Ω.Has (Probe.tap a : Probe S C.J X) y ∧
      Ω.Has (Probe.mask C.J a b : Probe S C.I X) (x-y) ∧ Ω.Has P y) ∧
    (∀ y : Ω.Val X, Ω.Typed C.J y →
      Ω.Has (Probe.mask C.J a b : Probe S C.I X) (x-y) → Ω.Has P y) := by
  have ht := h.mono (Probe.focus_mono C.le hf)
  rw [Probe.focus_tap a C.le] at ht
  obtain ⟨y,hy,hd⟩ := World.fragment C.le ht b
  exact ⟨⟨y,hy,hd,(World.has_focus_iff C.le hb hy.typed hd).mp h⟩,
    fun _ hs hm => (World.has_focus_iff C.le hb hs hm).mp h⟩

/-- Translate the three probes and their common world at once. -/
theorem shifted {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
    {I J : Sector} (C : Cut) (a : Plane)
    {P : Probe S I X} {Q : Probe S J X} {T : Probe S C.J X}
    (h : ∀ (Ω : World S) (x y : Ω.Val X), Ω.Has P x → Ω.Has Q y →
      Ω.Has (T.focus C.I 0) (x*y)) :
    ∀ (Ω : World S) (x y : Ω.Val X), Ω.Has (P.shift a) x → Ω.Has (Q.shift a) y →
      Ω.Has ((T.shift a).focus C.I a) (x*y) := by
  intro Ω x y hx hy
  have he := Probe.shift_focus T 0 a C.le
  rw [zero_add] at he
  rw [← he]
  rw [← World.has_shift (a := -a),Probe.shift_shift,add_neg_cancel,Probe.shift_zero] at hx hy ⊢
  exact h (Ω.shift (-a)) x y hx hy

end
end Erdos366.Gate
