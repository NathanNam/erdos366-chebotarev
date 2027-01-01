import TwoTaps
import OAI.NumberTheory.Beal.ProbeCalculus.Partition

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

variable {L : PriceModel} {X V W U : Type} [Fintype X] [Nonempty X]
  {b : Body L X} {A : Env X} {I : Sector} {q p : Plane} {f : X → V}

/- Read a function at one site from two values held there. -/
omit [Nonempty X] in
theorem compute {g : X → W} {u : X → U}
    (hf : Holds b (tap L p f)) (hg : Holds b (tap L p g))
    (hu : ∀ x y, f x = f y → g x = g y → u x = u y) : Holds b (tap L p u) := by
  have h := hf.add hg
  rw [← tap_pair] at h
  exact h.mono (tap_mono _ _ (fun x y he => hu x y (congrArg Prod.fst he) (congrArg Prod.snd he)))

theorem cool (hb : b.Sep) (hf : A.Typed I f) (hh : Holds b (tap L q f))
    (h : ∀ s ∈ I, temp s p ≤ temp s q) :
    (b + tap L p f).cost A = b.cost A := by
  have ha : Holds b (taps L {q} f) := by rw [taps_singleton]; exact hh
  have hd : ∀ s ∈ I, ∀ a ∈ ({p} : Finset Plane), temp s a ≤ topTemp {q} s := by
    simp only [Finset.mem_singleton, topTemp_singleton]
    rintro s hs a rfl
    exact h s hs
  simpa only [taps_singleton] using cost_taps_eq hb hf (Finset.singleton_nonempty _) ha {p} hd

theorem charge [Fintype V] [Nonempty V] (hb : b.Sep) (hf : A.Typed I f)
    (hh : Holds b (tap L q f)) (p : Plane) :
    (b + tap L p f).cost A ≤ b.cost A +
      (I.w {q,p} - I.dot q) * Real.log (Fintype.card V) := by
  have ha : Holds b (taps L {q} f) := by rw [taps_singleton]; exact hh
  have h := (Carry.entropy_taps f hb hf (Finset.singleton_nonempty _) ha {p}).2
  rw [taps_singleton, Finset.singleton_union, Sector.w_singleton] at h
  have hn : 0 ≤ I.w {q,p} - I.dot q := by
    rw [← Sector.w_singleton]
    exact sub_nonneg.mpr (I.w_mono (Finset.singleton_nonempty _) (by simp))
  exact sub_le_iff_le_add'.mp
    (h.trans (mul_le_mul_of_nonneg_left (CarryCut.alphabet_bound f) hn))

end
end Erdos366.Splice
