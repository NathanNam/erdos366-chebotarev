import SpliceApprox
import SpliceLeft
import SpliceRight

/-! Simultaneous family of Plans on the generated order profiles. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Interlace GainLink.Packet
set_option maxHeartbeats 5000000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open GainLink NumberField Filter
open scoped Topology
namespace Net
variable {A : System K n}

def variant (hd : x*d-y*c=1) (h : works x y c d A) (σ : K →+* ℂ)
    (s : Coord n A.S → K) (t : A.S → K) (hs : ∀ i, s i ≠ 0) (ht : ∀ i, t i ≠ 0) :
    Plan x y n A.raw A.scalars where
  old i := s i • (rightMatrix A t).row i
  r := A.r
  unique := h.1
  c := c
  d := d
  det := hd
  free g u hu k _ := left_free s hs ((right_valid hd h σ t ht g u hu).1 k)
  grades g u hu := left_adapted s hs (right_valid hd h σ t ht g u hu).2

def Approximated (A : System K n) (x y c d : K) :=
  ∃ (F : ℕ → Plan x y n A.raw A.scalars)
    (Y : (K →ₐ[ℚ] ℂ) → Matrix (Coord n A.S) (Coord n A.S) ℂ),
    (∀ l, (F l).c = c ∧ (F l).d = d ∧ (F l).r = A.r) ∧
    (∀ (τ : K →ₐ[ℚ] ℂ) i j,
      Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (Y τ i j))) ∧
    A.UnitCuts x y c d allPieces label (goal allPieces n) Y

theorem convergence (hd : x*d-y*c=1) (σ : K →+* ℂ) (d₀ : Listing (Aut K))
    (hj : 0 < J) (he : Even n) :
    (construct x y c d n J d₀).Approximated x y c d := by
  let A := construct x y c d n J d₀
  have h : A.works x y c d := constructed hd he hj d₀
  obtain ⟨r,hr⟩ := calibrated hd (allPieces (K:=K)) label d₀ hj he
  obtain ⟨s,t,hs,ht,ha⟩ := approximants A r
  refine ⟨fun l => variant hd h σ (s l) (t l) (hs l) (ht l),
    fun τ => rescale A.X τ (r (InfinitePlace.mk τ.toRingHom)),fun _ => ⟨rfl,rfl,rfl⟩,?_,hr⟩
  exact ha

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.variant
#print axioms Net.convergence
