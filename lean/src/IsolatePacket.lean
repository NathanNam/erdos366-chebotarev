import IsolateCertified

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
open Chain Volume LiftChain
variable {x y c d : K} {k : ℕ}

/-- A single-slot, single-level test, with no approximation or analytic input. -/
def Test {I J : Type} [Fintype I] [Fintype J] (x y c d : K) (g : Aut K)
    (τ : K →ₐ[ℚ] ℂ) (R : I → Coord n J → ℂ)
    (b : I → ℕ) (a : Coord n J → ℕ) (v : ℕ) : Prop :=
  ∀ e : Active a v ≃ Active b v, Built (Matrix.of fun i j' : Active a v =>
    observe x y c d g τ (R (e i).val) j'.val)

variable (T : Slots K M) (n j k : ℕ)

def GradeLift : Prop :=
  ∀ (hk : 0 < k) (X : ℝ), 192 ≤ X → ∀ (x y : K) (P : Short T x y n j),
    ∃ F : (fixedBatch T n j).Layout hk X x y n,
      F.c = P.c ∧ F.d = P.d ∧ F.old = expand k P.old

def MinorLift : Prop :=
  ∀ (hk : 0 < k) (X : ℝ), 192 ≤ X → ∀ (x y c d : K), x*d-y*c=1 →
    ∀ (g : Aut K) (u : Freq) (v : ℕ), 0 < v → ∀ (τ : K →ₐ[ℚ] ℂ)
      (R : Supply T n j → Coord n (Move K n j) → ℂ),
    let W := fixedBatch T n j
    let b := fun i => W.delivered i g u.val
    let a := finalOrders W.displaced n g u.val
    Nonempty (Active a v ≃ Active b v) → Test x y c d g τ R b a v →
      Test x y c d g τ (expand k R) (fun i => (W.sheet hk).sourceOrders X i g u.val)
        (finalOrders (W.scalar k X) n g u.val) v

theorem cast_plan {I J : Type} {q q' : I → Profile (Aut K)} {f : J → Profile (Aut K)}
    (h : q = q') (F : Plan x y n q' f) :
    let P : Plan x y n q f := by rw [h]; exact F
    P.c = F.c ∧ P.d = F.d ∧ P.old = F.old := by
  subst q'
  exact ⟨rfl,rfl,rfl⟩

theorem sheet_flag {I J : Type} [Fintype I] [Fintype J]
    {r : ℕ} (E : Sheet T I r) (hr : 0 < r) (hP : 1 ≤ Fintype.card I)
    (X : ℝ) (D : Mesh) (hs : ∀ i, (E.station i).Supports D X)
    (f : J → Prof K) (hf : ∀ a, D.Step (f a))
    (F : Plan x y n (E.sourceOrders X) f) :
    let P := (E.inputs hr hP X D hs f hf F).flag
    P.c = F.c ∧ P.d = F.d ∧ P.old = F.old := by
  exact cast_plan n (E.count X) F

end Census
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.cast_plan
#print axioms Census.sheet_flag
