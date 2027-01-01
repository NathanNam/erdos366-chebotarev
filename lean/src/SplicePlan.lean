import SpliceUse

/-! Use every positive real frequency, the prescribed 192 trace and one
class per automorphism. This Plan takes the auxiliary profiles directly.
The decomposition of these profiles into scalar packets is separate. -/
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

namespace Net
abbrev System (K : Type) [Field K] [NumberField K] (n : ℕ) := Net K (Samples K) n

def allPieces (z : Samples K) : Spec := traceSpec z.2

def raw (A : System K n) (i : Coord n A.S) : Profile (Aut K) := fun g u =>
    if hu : 0 < u then A.incoming allPieces (g,⟨u,hu⟩) i else 0

def scalars (A : System K n) (j : A.S) : Profile (Aut K) := fun g u =>
    if hu : 0 < u then A.dst (g,⟨u,hu⟩) j else 0

variable {A : System K n}

theorem raw_eq (A : System K n) (g : Aut K) (u : ℝ) (hu : 0 < u) :
    (fun i => A.raw i g u) = A.incoming allPieces (g,⟨u,hu⟩) := by
  funext i
  simp only [raw,dite_eq_left hu]

theorem scalars_eq (A : System K n) (g : Aut K) (u : ℝ) (hu : 0 < u) :
    finalOrders A.scalars n g u = A.outgoing (goal allPieces n) (g,⟨u,hu⟩) := by
  funext i
  cases i with
  | inl i => rfl
  | inr j => exact dite_eq_left hu

def works (x y c d : K) (A : System K n) := A.Valid allPieces label x y c d (goal allPieces n)

theorem witness (h : works x y c d A) (g : Aut K) (u : ℝ) (hu : 0 < u) (σ : K →+* ℂ) :
    Nonempty (Guide (reading A.X x y c d g) (fun i => A.raw i g u)
      (finalOrders A.scalars n g u) (priorities n A.r) σ) := by
  rw [raw_eq A g u hu,scalars_eq A g u hu]
  exact Valid.guide h (g,⟨u,hu⟩) σ

def packetPlan (hd : x*d-y*c=1) (h : works x y c d A) (σ : K →+* ℂ) :
    Plan x y n A.raw A.scalars where
  old := A.X.row
  r := A.r
  unique := h.1
  c := c
  d := d
  det := hd
  free g u hu k _ := by
    obtain ⟨D⟩ := witness h g u hu σ
    let _ : LinearOrder (Coord n A.S) := Guide.rankOrder (priorities n A.r)
    exact D.asCert.packet_free hd k
  grades g u hu := by
    rw [raw_eq A g u hu,scalars_eq A g u hu]
    exact (Valid.grades h hd (g,⟨u,hu⟩) σ).2

def construct (x y c d : K) (n J : ℕ) (order : Listing (Aut K)) : System K n :=
  matrix n allPieces label x y c d (schedule order n J J)

theorem constructed (hd : x*d-y*c=1) (he : Even n) (hj : 0 < J) (order : Listing (Aut K)) :
    works x y c d (construct x y c d n J order) :=
  all_events hd allPieces label order hj he

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.witness
#print axioms Net.packetPlan
#print axioms Net.constructed
