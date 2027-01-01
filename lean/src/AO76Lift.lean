import AO76Exact

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

open Erdos366.Carry Erdos366.CarryCut
variable {X ι : Type} {r : ℕ} {I J K : Sector} {P : Plane} {d H s : ℝ}

abbrev Box (ι : Type) (r : ℕ) := ι → ZMod (modulus r)

def reduce (r : ℕ) (u : ι → ℤ) : Box ι r := fun j => (u j : ZMod (modulus r))

def liftBox (v : Box ι r) : ι → ℤ := fun j => center (v j)

def keep (w : X × Fresh ι r) := liftBox w.2.1

def liftDiff (x : X → ι → ℤ) (r : ℕ) (w : X × Fresh ι r) :=
  liftBox (reduce r (old x r w) - witness w)

theorem residual (x : X → ι → ℤ) (w : X × Fresh ι r) :
    diff (reduce r ∘ x) w + discarded w = reduce r (old x r w) - witness w := by
  change reduce r (x w.1) - (w.2.1 + w.2.2) + w.2.2 = reduce r (x w.1) - w.2.1
  abel

theorem integer (x : X → ι → ℤ) (w : X × Fresh ι r) :
    old x r w - keep w = liftDiff x r w + vector r x w := by
  funext i
  exact decompose (x w.1 i) (w.2.1 i)

theorem keep_bound {Y S : ℝ} (hr : (modulus r : ℝ) ≤ 2*Real.exp (Y+S))
    (w : X × Fresh ι r) (i : ι) : ((keep w i).natAbs : ℝ) ≤ Real.exp (Y+S) :=
  lift_bound hr _

theorem dominate (P : Plane) (I : Sector) : ∃ d : ℝ, 0 ≤ d ∧ ∀ a ∈ I, temp a P ≤ d := by
  obtain ⟨d,hd⟩ := (isCompact_Icc (a := I.lo) (b := I.hi)).bddAbove_image
    (continuous_temp P).continuousOn
  exact ⟨max 0 d, le_max_left ..,fun a ha =>
    (hd (Set.mem_image_of_mem _ ha)).trans (le_max_right ..)⟩

theorem scale (hs : 0 ≤ s) (hp : ∀ a ∈ J, H ≤ temp a P) (hd : ∀ a ∈ I, temp a P ≤ d) :
    (∀ a ∈ J, s*H ≤ temp a (s • P)) ∧
    (∀ a ∈ I, temp a (s • P) ≤ temp a (up (s*d))) := by
  constructor
  · intro a ha
    rw [temp_smul]
    exact mul_le_mul_of_nonneg_left (hp a ha) hs
  · intro a ha
    rw [temp_smul,temp_up]
    exact mul_le_mul_of_nonneg_left (hd a ha) hs

end
end Erdos366.Splice
