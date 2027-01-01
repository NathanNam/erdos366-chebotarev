import SK1067End
import SK692End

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
open Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {H D K : Type} [Fintype D] [DecidableEq D] [Fintype H] [Field K]
    {N : ℕ} (W : Plan692 H D N) (φ : K →+* ℂ)
set_option maxHeartbeats 1300000
set_option maxRecDepth 40000

def fit1068 (C : D → ℝ) (A ε M : ℝ) (R : Run692 K W φ)
    (Z : Matrix D D (MvPolynomial H K)) : Prop :=
  (∀ i j, MvPolynomial.constantCoeff (Z i j) = 0) ∧ Z.IsSymm ∧
    ∀ z ∈ disk W.ρ, ∀ a u, Inputs A a u W.bs.length → ∀ t : ℂ, ‖t‖ ≤ Real.exp (-M) →
      let y := line674 φ z t a (star a) u R.ps W.e (R.B.map φ) (MvPolynomial.eval₂ φ z ∘ R.r)
      let V := valueZ (Z.map (MvPolynomial.eval₂ φ z)) t
      let s := Erdos366.Head.state W.ρ (tail W.p) W.bs W.e W.μ z a u
      V.IsSymm ∧ ‖two251 C V‖ < 1 ∧
        |Q (two251 C V) (one251 C y)/2 - Q s.X s.W/2| < ε

theorem choose1068 (hφ : ¬ ComplexEmbedding.IsReal φ)
    (C : D → ℝ) (hs : ∀ i, (Real.exp (W.ρ (W.e i)) : ℂ) =
      (Real.exp (C i) : ℂ) * inlet (tail W.p) W.bs i i)
    {A ε : ℝ} (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ (R : Run692 K W φ) (Z : Matrix D D (MvPolynomial H K)),
      ∀ᶠ M : ℝ in Filter.atTop, fit1068 W φ C A ε M R Z := by
  obtain ⟨γ,δ,ps,B,r,Z,hγ,hδ,hp,hB,hr,hZ,hS,hfit⟩ :=
    realize673 W.ρ (tail W.p) W.bs W.e W.μ C φ (dense690 φ hφ)
      W.ha W.l W.hi W.ho hs ha he
  let R : Run692 K W φ := ⟨δ,ps,B,r,hδ,hp,hB,hr⟩
  refine ⟨R,Z,?_⟩
  filter_upwards [eventually_ge_atTop (-Real.log γ)] with M hM
  refine ⟨hZ,hS,?_⟩
  intro z hz a u hu t ht y V s
  have hy : y = valueY (z ∘ W.e) (B.map φ) (Erdos366.Chain.output φ z t a (star a) u ps)
      (MvPolynomial.eval₂ φ z ∘ r) t := by
    funext i
    simp only [y,line674,R,valueY,Pi.add_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,
      Function.comp_apply]
  rw [hy]
  exact hfit z hz a u hu t (disk_small hγ hM ht)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fit1068
#print axioms Erdos366.Skeleton.Neutral.choose1068
