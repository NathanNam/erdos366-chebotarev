import OrthoRead

/-! Use one companion in all physical exchanges and a completely
different one for every final readout. The raw matrix does not change. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}

variable {c' d' : K} {A : Net K Z n}

theorem switch_inverse (hd : x*d-y*c=1) (hd' : x*d'-y*c'=1) (g : Aut K) :
    mono n d (-y) (-c) x g * shift n (g.symm (c*d'-d*c')) =
      mono n d' (-y) (-c') x g := by
  have h₁ : d + -y * (c*d'-d*c') = d' := by linear_combination d' * hd - d * hd'
  have h₂ : -c + x * (c*d'-d*c') = -c' := by linear_combination c * hd' - c' * hd
  unfold mono shift
  rw [powerMatrix_mul]
  simp only [mul_one,mul_zero,zero_add,← map_mul,← map_add,h₁,h₂]

theorem reread (hd : x*d-y*c=1) (hd' : x*d'-y*c'=1)
    (h : A.Valid p cl x y c d w) (hw : ∀ z, Monotone (w z)) :
    A.Valid p cl x y c' d' w := by
  refine ⟨h.1,fun z σ => ?_⟩
  obtain ⟨D⟩ := h.2 z σ
  have G := right_mix D (hw z) ((cl z).symm (c*d'-d*c'))
  have he : liftBasis A.S (mono n d (-y) (-c) x (cl z)) *
      liftBasis A.S (shift n ((cl z).symm (c*d'-d*c'))) =
      liftBasis A.S (mono n d' (-y) (-c') x (cl z)) := by
    simp [liftBasis,Matrix.fromBlocks_multiply]
    simpa only [map_sub,map_mul] using switch_inverse (n:=n) hd hd' (cl z)
  rw [Matrix.mul_assoc,he] at G
  exact ⟨G⟩

open Net

theorem independent (hd : x*d-y*c=1) (hd' : x*d'-y*c'=1) (σ : K →+* ℂ)
    (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) :
    let A := construct x y c d n J d₀
    ∃ r : InfinitePlace K → A.S → ℝ, Attains A x y c' d' (limitRows A r) := by
  apply attainable hd' σ
  · apply reread hd hd' (constructed hd he hj d₀)
    exact (complete allPieces label d₀ hj he).monotone (fun _ _ _ _ => le_rfl)
  · exact fun v => balanced_matrix x y c d allPieces label _ d₀ hj he

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho

#print axioms reread
#print axioms independent
