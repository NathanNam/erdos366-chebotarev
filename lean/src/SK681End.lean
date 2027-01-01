import SK678End
import SK680End
import SK673End
import SK668End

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


open Erdos366.Sim
variable {I D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Erdos366.Chain.Link I D)} {e : D → I}
set_option maxHeartbeats 4200000
set_option maxRecDepth 17000

open Gauss PowerPrice Finset WindowPrice Erdos366.Change
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J D bs.length) (b : ℝ)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)

open Matrix Erdos366.Head Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable [Fintype J] [Fintype I] [Fintype X]
    (φ : K →+* ℂ) (C : D → ℝ) (R : D → Fin (bs.length+1) → ℝ)
    (T : Fin bs.length → ℝ) (p : D → ℝ) (μ : ℕ → D → ℂ)
local notation "ρ₀" => radii663 hb C R T
set_option maxHeartbeats 14000000
set_option maxRecDepth 33000

theorem program681 (hf : DenseRange φ)
    (hs : ∀ i, (P.win i).cut.J = (P.win i).cut.I) (hd : ∀ i, (P.win i).d = 1)
    (ha : Aligned ρ₀ (tail p) bs) (l : D → ℝ) (hi : Function.Injective l)
    (ho : ∀ i j, inlet (tail p) bs i j ≠ 0 → l j ≤ l i)
    (hc : ∀ i, (Real.exp (ρ₀ (e i)) : ℂ) = (Real.exp (C i) : ℂ) * inlet (tail p) bs i i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (M δ : ℝ) (ps : Program I D K) (B : Matrix D D K)
      (r : D → MvPolynomial I K) (Z : Matrix D D (MvPolynomial I K)),
      0 ≤ M ∧ 0 < δ ∧ Prepared ρ₀ (tail p) φ δ bs ps ∧ Erdos366.Head.ordered l B ∧
      (∀ i, MvPolynomial.constantCoeff (r i) = 0) ∧
      (∀ i j, MvPolynomial.constantCoeff (Z i j) = 0) ∧ Z.IsSymm ∧
      ∀ {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
        (σ : L →+* ℂ) (ι a : K →+* L), σ.comp ι = φ →
        (∀ k, σ (a k) = star (σ (ι k))) →
      ∀ (b H α m : ℝ), M ≤ m → ∀ t : Option (Var (P.Assign b) P.Term) → ℂ,
        (∀ o, ‖t o‖ = Real.exp (o.elim (-m) (fun j => shift384 P b C R T j -
          b*sensorF210 P b α j))) →
        ∀ x : P.Assign b,
        let ev := ev331 (noise298 P b) σ t
        let y := ev ∘ raw677 P b hb ι a ι ps B r H x
        let W := (matrix678 P b hb ι Z).map ev
        let s := measured666 P b hb σ t ι H x ρ₀ (tail p) μ
        W.IsSymm ∧ ‖two251 C W‖ < 1 ∧
          |Erdos366.Change.Q (two251 C W) (one251 C y)/2 - score655 s/2| < ε := by
  obtain ⟨Y,hY,hy⟩ := bound680 P φ hs hd
  obtain ⟨γ,δ,ps,B,r,Z,hγ,hδ,hp,hB,hr,hZ,hS,hfit⟩ :=
    realize673 ρ₀ (tail p) bs e μ C φ hf ha l hi ho hc (zero_le_one.trans hY) he
  refine ⟨max 0 (-Real.log γ),δ,ps,B,r,Z,le_max_left _ _,hδ,hp,hB,hr,hZ,hS,?_⟩
  intro L _ _ _ σ ι a hσ hstar b H α m hm t ht x
  have hz : edges663 P b hb σ t ∈ disk ρ₀ :=
    torus_subset ρ₀ (torus663 P b hb σ t ht)
  have hu (i : D) (j : Fin bs.length) :
      ‖t (some (.inl ⟨i,j.castSucc,some (P.core i)⟩))‖ = 1 := by
    rw [ht]
    change Real.exp (0-b*0) = 1
    rw [mul_zero,sub_zero,Real.exp_zero]
  have hv : ‖t none‖ ≤ γ :=
    disk_small hγ ((le_max_right _ _).trans hm) (ht none).le
  have hh := hfit _ hz _ _ (hy σ ι hσ b H α m C R T t ht x) (t none) hv
  dsimp only
  rw [vector678 P b hb ι a σ t ι ps B r H x hs hd hstar hu,tensor678,hσ]
  exact hh

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.program681
