import SK382End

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


open PowerPrice
variable {K X J I : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J I N) (b : ℝ)
local notation "ν₀" => Var (P.Assign b) P.Term

def targets384 (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    (i : I) : Fin (N+1) → ℝ :=
  Fin.cases (C i - Real.log (R i 0))
    (fun j => Real.log (R i j.castSucc * T j) - Real.log (R i j.succ))

def shift384 (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T : Fin N → ℝ) : ν₀ → ℝ
  | .inl ⟨i,j,none⟩ => targets384 C R T i j
  | .inl ⟨_,_,some _⟩ => 0
  | .inr _ => 0

variable [Fintype I]

theorem noise384 (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    (l : ν₀) (hl : l ∈ noise298 P b) : shift384 P b C R T l = 0 := by
  obtain ⟨⟨i,j,a⟩,_,rfl⟩ := Finset.mem_image.mp hl
  rfl

theorem edge384 {F : Type} [Field F] (α : ℝ)
    (χ : ν₀ → F) (hχ : phases209 χ) (τ : F →+* ℂ) (z : Option ν₀ → ℂ) (M : ℝ)
    (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l =>
      shift384 P b C R T l - b*sensorF210 P b α l))) (i : I) (j : Fin (N+1)) :
    let u := fun o => τ (lift209 χ o) * z o
    ‖ev331 (noise298 P b) τ u (edge333 P b (ins331 (noise298 P b)) i j)‖ =
      Real.exp (targets384 C R T i j) := by
  intro u
  have h : ‖τ (χ (pulse290 P b i j))‖ = 1 := by
    obtain ⟨m,hm,he⟩ := hχ (pulse290 P b i j)
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp
    rw [← norm_pow,← map_pow,he,map_one,norm_one]
  rw [edge333,insert331,MvPolynomial.eval₂Hom_X']
  change ‖τ (χ (pulse290 P b i j)) * z (some (pulse290 P b i j))‖ = _
  rw [norm_mul,h,one_mul,hz]
  change Real.exp (targets384 C R T i j - b * 0) = _
  rw [mul_zero,sub_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.targets384
#print axioms Erdos366.Skeleton.Neutral.shift384
#print axioms Erdos366.Skeleton.Neutral.noise384
#print axioms Erdos366.Skeleton.Neutral.edge384
