import CrossMesh
import CrossWitness

/-! A finite packet with a small determinant defect, a linear norm
bound and a quadratic mass bound. This theorem has no costs among
its hypotheses. No bound on the other three errors is asserted. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net
variable [IsGalois ℚ K] {ζ u : K}

def massCoeff (K : Type) [Field K] [NumberField K] (J : ℕ) :=
  rowConstant K J * 4

theorem mass_nonneg (K : Type) [Field K] [NumberField K] (J : ℕ) :
    0 ≤ massCoeff K J := by
  unfold massCoeff rowConstant
  positivity

theorem packet_witness (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) (hn : 1 ≤ n) :
    ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
      (D : Inputs (1-u) (ζ-ζ^2*u) P S L n) (F : ℕ → D.Plans)
      (X : (K →ₐ[ℚ] ℂ) → P → Coord n S → ℂ),
      D.mesh = grid ∧ D.flag.c = (1+2*ζ)/3 ∧ D.flag.d = (1-ζ)/3 ∧
      (∀ l, (F l).c = D.flag.c) ∧ (∀ l, (F l).d = D.flag.d) ∧
      (∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ ((F l).old i j)) atTop (𝓝 (X τ i j))) ∧
      D.Ideal X ∧
      (∀ τ, Inputs.idealHS2 X τ < (coeff K J * (n:ℝ))^2) ∧
      (∑ i, R (counts D.marked i)) ≤ massCoeff K J * Module.finrank ℚ K * (n:ℝ)^2 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, |(D.replaceFlag (F l)).defect| < ε ∧
        ∀ τ, (D.replaceFlag (F l)).HS2 τ ≤ (coeff K J * (n:ℝ))^2 := by
  obtain ⟨t,_,r,_,ha,hs⟩ := middle hz hu σ d₀ hj he hn
  let A := construct (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) n J d₀
  obtain ⟨hq,hf⟩ := steps (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) n J d₀
  obtain ⟨L,fl,D,F,hm,hp,_,hc,hd,hc',hd',ht,hi,hlim⟩ := realize ha hq hf hs he
  refine ⟨Coord n A.S,A.S,L,inferInstance,A.fin,fl,D,F,fun τ i j => limitRows A r τ i j,
    hm,hc,hd,hc',hd',ht,hi,hs,?_,hlim⟩
  exact total_mass (1-u) (ζ-ζ^2*u) (firstC ζ u t) (secondC ζ u t) d₀ hj he hn D hm hp

theorem finite_packet (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
      (D : Inputs (1-u) (ζ-ζ^2*u) P S L n),
      D.mesh = grid ∧ D.flag.c = (1+2*ζ)/3 ∧ D.flag.d = (1-ζ)/3 ∧
      (∀ τ, D.HS2 τ ≤ (coeff K J * (n:ℝ))^2) ∧
      (∑ i, R (counts D.marked i)) ≤ massCoeff K J * Module.finrank ℚ K * (n:ℝ)^2 ∧
      |D.defect| < ε := by
  obtain ⟨P,S,L,fp,fs,fl,D,F,_,hm,hc,hd,hc',hd',_,_,_,hr,hlim⟩ :=
    packet_witness hz hu σ d₀ hj he hn
  obtain ⟨l,hsmall,hs⟩ := (hlim ε hε).exists
  exact ⟨P,S,L,fp,fs,fl,D.replaceFlag (F l),hm,(hc' l).trans hc,(hd' l).trans hd,hs,hr,hsmall⟩

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms packet_witness
#print axioms finite_packet
