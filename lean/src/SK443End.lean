import SK432End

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


open Gauss PowerPrice Finset WindowPrice
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
    (a : K →+* F)
local notation "U₀" => noise298 P b
local notation "U₁" => unitSet302 U₀
local notation "V₀" => aux342 P b F
local notation "Q₀" => MvPolynomial (↥U₁ ⊕ ↥U₁) F
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000

theorem member443 {μ : Type} {u : Finset μ} {l : μ} (h : l ∈ u) : some l ∈ unitSet302 u :=
  Finset.mem_image.mpr ⟨l,h,rfl⟩

def index443 (i : Fin 2) (j : Fin N) : ↥U₁ :=
  ⟨some (.inl ⟨i,j.castSucc,some (P.core i)⟩),
    member443 (mem432 P b i j.castSucc (P.core i))⟩

def dual443 (i : Fin 2) (j : Fin N) (w : 𝓞 K × Seed b) : Q₀ :=
  MvPolynomial.C (a w.1) +
    MvPolynomial.C (Seed.value F w.2)⁻¹ * MvPolynomial.X (.inr (index443 P b i j))

theorem inverse443 (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (w : Seed b) :
    IsIntegral ℤ (Seed.value F w)⁻¹ := by
  obtain ⟨n,hn,he⟩ := (Seed.value_finOrder F w).exists_pow_eq_one
  exact IsIntegral.of_pow hn (by rw [inv_pow,he,inv_one]; exact isIntegral_one)

theorem integral443 (i : Fin 2) (j : Fin N) (w : 𝓞 K × Seed b) :
    dual443 P b a i j w ∈ intPoly _ F :=
  add_mem (intPoly_C (w.1.prop.map a.toIntAlgHom))
    (mul_mem (intPoly_C (inverse443 b F w.2)) (intPoly_X _))

theorem evaluate443 (i : Fin 2) (j : Fin N) (w : 𝓞 K × Seed b)
    {B : Type} [Field B] (σ : F →+* B) (z : Option (Var (P.Assign b) P.Term) → B) :
    ev331 U₀ σ z (MvPolynomial.rename (corner400 U₀) (dual443 P b a i j w)) =
      σ (a w.1) + (σ (Seed.value F w.2))⁻¹ *
        (z (some (.inl ⟨i,j.castSucc,some (P.core i)⟩)))⁻¹ := by
  rw [dual443, map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_C,
    MvPolynomial.rename_X, map_add, map_mul, ev331, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',map_inv₀]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.member443
#print axioms Erdos366.Skeleton.Neutral.index443
#print axioms Erdos366.Skeleton.Neutral.dual443
#print axioms Erdos366.Skeleton.Neutral.inverse443
#print axioms Erdos366.Skeleton.Neutral.integral443
#print axioms Erdos366.Skeleton.Neutral.evaluate443
