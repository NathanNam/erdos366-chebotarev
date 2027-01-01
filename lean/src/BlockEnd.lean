import BlockCover

/-! Sufficient hypotheses for the plan, convergence, and active volume
parts of ChainBounds. No bound on any remaining cost is assumed or proved. -/
namespace Global366.SlotEnergy.Component.SymBlock
open Chain GainLink.Packet Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {K L : Type} [Field K] [NumberField K] [Fintype L] {n t : ℕ} {up : Bool}
    {x y : K} (D : Inputs x y (Positions n t up) (Residue n t up) L n)
    (sel : Mask n) (g₀ : Aut K)

def Success : Prop :=
  ∃ F : ℕ → D.Plans,
    (∀ (τ : K →ₐ[ℚ] ℂ) i j,
      Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (targetRows D sel g₀ τ i j))) ∧
    Chain.Covers D (targetRows D sel g₀) ∧
    D.Factors F ∧
    (Even n → Tendsto (fun l => (D.replaceFlag (F l)).defect) atTop (𝓝 0))

theorem convergence (σ : K →+* ℂ) (fit : Fits sel (counts D.marked) D.scalar)
    (hs : Compatible x y D.flag.c D.flag.d g₀ D.scalar)
    (ha : Agrees D sel g₀) : Success D sel g₀ := by
  obtain ⟨r,hr,hlim⟩ := approx_frame t up sel x y D.flag.c D.flag.d g₀
  let F : ℕ → D.Plans := fun l => makePlan σ D.flag.det fit hs (r l) (hr l)
  have hc := covers D sel g₀ fit ha
  have hf : D.Factors F := Inputs.factor_of_ideal (F:=F) (fun _ => rfl) (fun _ => rfl)
    hlim (Chain.covers_ideal hc)
  exact ⟨F,hlim,hc,hf,fun he => Inputs.limit_defect he hf⟩

theorem common (σ : K →+* ℂ) (fit : Fits sel (counts D.marked) D.scalar)
    (hf : ∀ g, frame n t up x y D.flag.c D.flag.d g = frame n t up x y D.flag.c D.flag.d g₀)
    (hp : ∀ g τ, price n t up x y g τ = price n t up x y g₀ τ) :
    Success D sel g₀ :=
  convergence D sel g₀ σ fit (compatible_of_frame D.scalar hf) (agrees_of_common D sel g₀ hf hp)

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms convergence
#print axioms common
