import SK670End
import SK671End
import SK672End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Noise Matrix Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Change
open scoped Matrix.Norms.L2Operator
variable {I D : Type} [Fintype D] [DecidableEq D] [Fintype I]
    (ρ : I → ℝ) (T : Matrix D D ℂ) (bs : List (Erdos366.Chain.Link I D))
    (e : D → I) (μ : ℕ → D → ℂ) (C : D → ℝ)
set_option maxHeartbeats 4800000
set_option maxRecDepth 21000

open Erdos366.Hermite
variable {R : Type} [CommRing R]

set_option maxHeartbeats 11000000

theorem realize673 (σ : R →+* ℂ) (hd : DenseRange σ)
    (ha : Aligned ρ T bs)
    (l : D → ℝ) (hi : Function.Injective l)
    (ho : ∀ i j, inlet T bs i j ≠ 0 → l j ≤ l i)
    (hs : ∀ i, (Real.exp (ρ (e i)) : ℂ) = (Real.exp (C i) : ℂ) * inlet T bs i i)
    {A ε : ℝ} (h : 0 ≤ A) (he : 0 < ε) :
    ∃ (α δ : ℝ) (ps : Program I D R) (B : Matrix D D R)
      (r : D → MvPolynomial I R) (Z : Matrix D D (MvPolynomial I R)),
      0 < α ∧ 0 < δ ∧ Prepared ρ T σ δ bs ps ∧ Erdos366.Head.ordered l B ∧
      (∀ i, MvPolynomial.constantCoeff (r i) = 0) ∧
      (∀ i j, MvPolynomial.constantCoeff (Z i j) = 0) ∧ Z.IsSymm ∧
      ∀ z ∈ disk ρ, ∀ a u, Inputs A a u bs.length → ∀ t : ℂ, ‖t‖ ≤ α →
      let v := output σ z t a (star a) u ps
      let y := valueY (z ∘ e) (B.map σ) v (MvPolynomial.eval₂ σ z ∘ r) t
      let W := valueZ (Z.map (MvPolynomial.eval₂ σ z)) t
      let s := state ρ T bs e μ z a u
      W.IsSymm ∧ ‖two251 C W‖ < 1 ∧
        |Q (two251 C W) (one251 C y)/2 - Q s.X s.W/2| < ε := by
  obtain ⟨γ,hγ,hscore⟩ := transfer672 ρ T bs e μ C ha h he
  obtain ⟨β,hβ,_,hst⟩ := stable670 ρ T bs e μ C ha h hγ
  obtain ⟨δ,ps,hδ,_,hp,hps⟩ := uniform_run ρ T σ hd ha h hβ
  obtain ⟨B,r,Z,hB,hb,hr,hZ,hS,happ⟩ := head671 ρ T bs e μ C σ hd hβ l hi ho hs
  refine ⟨min β δ,δ,ps,B,r,Z,lt_min hβ hδ,hδ,hp,hB,hr,hZ,hS,?_⟩
  intro z hz a u hin t ht v y W s
  have hsym : W.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [W,valueZ,Matrix.smul_apply,Matrix.map_apply]
    rw [hS.apply i j]
  have hq : Small (v - ideal ρ T z a u bs) β := by
    rw [exact_chain ρ T ha hz]
    exact fun i => (hps z hz t (ht.trans (min_le_right _ _)) a u hin i).le
  obtain ⟨h₁,h₂⟩ := happ z hz
  obtain ⟨hy,hW⟩ := hst z hz a u hin t (ht.trans (min_le_left _ _))
    (B.map σ) v (MvPolynomial.eval₂ σ z ∘ r) (Z.map (MvPolynomial.eval₂ σ z))
    (fun i j => (hb i j).le) hq (fun i => (h₁ i).le) (fun i j => (h₂ i j).le)
  exact ⟨hsym,hscore z hz a u hin y W hsym hy hW⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.realize673
