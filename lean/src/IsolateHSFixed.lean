import IsolateHSTransfer

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open GainLink.Packet NumberField Finset Station
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I J R K : Type} {k n : ℕ} [Field K] [NumberField K]

open Filter Exchange
variable {M j m : ℕ} {H : ℝ} {x y : K} (T : Slots K M)

abbrev Short (x y : K) (n j : ℕ) :=
  Plan x y n (fixedBatch T n j).delivered (fixedBatch T n j).displaced

/-- The same compact approximants may be used for all cutoffs. -/
structure Compact (x y : K) (n j : ℕ) (H : ℝ) (m : ℕ) where
  F : ℕ → Short T x y n j
  X : (K →ₐ[ℚ] ℂ) → Supply T n j → Coord n (Move K n j) → ℂ
  same_c : ∀ l, (F l).c = (F 0).c
  same_d : ∀ l, (F l).d = (F 0).d
  limit : ∀ (τ : K →ₐ[ℚ] ℂ) i a, Tendsto (fun l => τ ((F l).old i a)) atTop (𝓝 (X τ i a))
  bound : ∀ τ, Inputs.idealHS2 X τ ≤ (H * (n:ℝ)^m)^2

variable [IsGalois ℚ K]
variable {T} (C : Compact T x y n j H m)

/-- Only the graded lift and the normalized active minor condition
are requested at the packet level. -/
def Compact.Extended {L : Type} [Fintype L]
    (D : Inputs x y (Incoming (Supply T n j) (Move K n j) k)
      (Remaining (Supply T n j) (Move K n j) k) L n) : Prop :=
  (∀ l, Graded D (C.F l).old) ∧ D.Ideal (fun τ => expand k (C.X τ))

def Compact.Cofinal (k : ℕ) : Prop :=
  ∃ (Y : ℕ → ℝ) (hk : 0 < k) (hY : ∀ l, 192 ≤ Y l)
    (F : ∀ l, (fixedBatch T n j).Layout hk (Y l) x y n),
    Tendsto Y atTop atTop ∧
      ∀ N : ℕ, ∃ l ≥ N, C.Extended ((fixedBatch T n j).sequence hk
        (dyad_bounds (2*n)).1 (enough T n j k) hY F l)

theorem Compact.realizes (hn : 1 ≤ n) (hj : 1 ≤ j) (h : C.Cofinal k) :
    Realizes T x y (factorHS k (5*Module.finrank ℚ K*j) H) (max 1 m) j k n := by
  obtain ⟨Y,hk,hY,F,hy,hw⟩ := h
  refine ⟨Y,hk,hY,F,hy,fun N => ?_⟩
  obtain ⟨l,hl,hg,hi⟩ := hw N
  exact ⟨l,hl,transfer _ hn (Exchange.small T n hj) (fun t => (C.F t).old) C.X
    C.limit C.bound hg hi⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
#print axioms Compact.realizes
