import AO76Read

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

open Erdos366.Carry Erdos366.CarryCut
variable {X ι : Type} {r : ℕ} {I J K : Sector} {P : Plane} {d H s : ℝ}
variable [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {L : PriceModel} {A : Env X} {b : Body L X} {x : X → ι → ℤ} {Y S : ℝ}

/-- Concrete cut at scale s. The only new factors after the two floor
witnesses are the high residual, the discarded witness and the carry. -/
def cut (b : Body L X) (x : X → ι → ℤ) (r : ℕ) (d : ℝ) (P : Plane) (H s : ℝ) :=
  attach b (reduce r ∘ x) (s*d) + tap L (s • P) discarded +
    tap L (up (s*H)) (vector r x)

omit [Nonempty X] [Fintype ι] [DecidableEq ι] in
theorem reduced (hx : Holds b (tap L 0 x)) (r : ℕ) :
    Holds b (tap L 0 (reduce r ∘ x)) :=
  hx.mono (tap_mono _ _ (fun _ _ h => congrArg (reduce r) h))

omit [Nonempty X] in
theorem old_floor (hx : Holds b (tap L 0 x)) (r : ℕ) (d : ℝ) :
    Holds (attach b (reduce r ∘ x) d) (tap L 0 (old x r)) := by
  have h := hx.comap (Prod.fst : X × Fresh ι r → X)
  rw [comap_tap] at h
  exact (h.right _).right _

omit [Nonempty X] in
theorem kept_floor (b : Body L X) (x : X → ι → ℤ) (r : ℕ) (d : ℝ) (P : Plane) (H s : ℝ) :
    Holds (cut b x r d P H s) (tap L 0 keep) := by
  have h : Holds (base b (Box ι r)) (tap L 0 keep) :=
    (parts b (Box ι r)).1.mono (tap_mono _ _ (fun _ _ e => congrArg liftBox e))
  exact ((h.right _).right _).right _

theorem scale_width (K : Sector) (P : Plane) (hs : 0 ≤ s) :
    K.w ({0} ∪ {s • P}) - K.w {0} =
    s * (K.w ({0} ∪ {P}) - K.w {0}) := by
  simp only [Finset.singleton_union,Sector.w_singleton,Sector.dot_zero,sub_zero,Sector.w_pair]
  rw [← Sector.width_const_mul]
  apply K.width_congr
  intro a _
  simp only [temp_zero,temp_smul,mul_max_of_nonneg _ _ hs,mul_zero]

/-- Both witnesses are created at the floor. We subtract the actual
cost of the seed, including in the collapsed configuration s = 0. -/
theorem start (h : I.Bisect J K) (hd : 0 ≤ d) (hb : b.Sep)
    (ht : A.Typed I x) (hx : Holds b (tap L 0 x)) (r : ℕ) :
    (attach b (reduce r ∘ x) d).cost (arena A J K (Box ι r)) - b.cost A -
      (seed L (Box ι r) d).cost (world J K (Box ι r)) = 0 :=
  (subtraction h hd hb (ht.post (reduce r)) (reduced hx r)).1

end
end Erdos366.Splice
