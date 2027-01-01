import OrthoStart
import OrthoHexSplit

/-! Attainment on the full schedule. One family of Plans has the
prescribed volumes and an orthonormal initial symmetric corner. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net

def Attains (A : System K n) (x y c d : K)
    (Y : (K →ₐ[ℚ] ℂ) → Matrix (Coord n A.S) (Coord n A.S) ℂ) :=
  ∃ F : ℕ → Plan x y n A.raw A.scalars,
    (∀ l, (F l).c = c ∧ (F l).d = d ∧ (F l).r = A.r) ∧
    (∀ (τ : K →ₐ[ℚ] ℂ) i j,
      Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (Y τ i j))) ∧
    A.UnitCuts x y c d allPieces label (goal allPieces n) Y

theorem attainable {A : System K n} (hd : x*d-y*c=1) (σ : K →+* ℂ)
    (h : A.works x y c d)
    (hb : ∀ v, A.Balanced allPieces label (costAt x y v) (goal allPieces n)) :
    ∃ r : InfinitePlace K → A.S → ℝ, Attains A x y c d (limitRows A r) := by
  let B := startRows A
  have hv : B.works x y c d := start_valid h
  obtain ⟨r,hr⟩ := priced (Real.log hexScale) (A:=B) hv hb
  obtain ⟨s,t,hs,ht,ha⟩ := approximate (Real.log hexScale) B r
  exact ⟨r,fun l => variant (A:=B) hd hv σ (s l) (t l) (hs l) (ht l),
    fun _ => ⟨rfl,rfl,rfl⟩,ha,hr⟩

theorem orthonormal (hd : x*d-y*c=1) (σ : K →+* ℂ) (d₀ : Listing (Aut K))
    (hj : 0 < J) (he : Even n) :
    let A := construct x y c d n J d₀
    ∃ r : InfinitePlace K → A.S → ℝ, Attains A x y c d (limitRows A r) ∧
      ∀ τ, Inputs.idealHS2 (fun ρ i j => limitRows A r ρ i j) τ =
        ((n:ℝ)+1) + otherHS (limitRows A r τ) := by
  let A := construct x y c d n J d₀
  have hc : A.Corner := corner_matrix x y c d allPieces label n _
  obtain ⟨r,hr⟩ := attainable hd σ (constructed hd he hj d₀)
    (fun v => balanced_matrix x y c d allPieces label _ d₀ hj he)
  exact ⟨r,hr,fun τ => idealHS2_split (limitRows A r) τ (initial_correct hc r τ)⟩

theorem Attains.approx {A : System K n}
    {Y : (K →ₐ[ℚ] ℂ) → Matrix (Coord n A.S) (Coord n A.S) ℂ}
    (h : Attains A x y c d Y) : A.Approximated x y c d := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F,Y,hF⟩

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms attainable
#print axioms orthonormal
#print axioms Attains.approx
