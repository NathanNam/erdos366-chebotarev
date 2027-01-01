import SK1233End
import SK1184End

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


open Gauss
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.univBose
set_option maxHeartbeats 5200000
set_option maxRecDepth 36000
variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A] [CharZero A]
    {i : K →+* A} {U : Gauss.System i} (Z : Gauss.Zoom U)
    (v₀ : FinPlace K) {v : FinPlace K} {κ : ℝ} (hk : 0 < κ)

def support1234 (hk : 0 < κ) (z : ∀ j, U.Ω v (κ / Z.b j)) : ScaledModel v κ :=
  ScaledModel.ofPrices v κ (U.arena.emb.comp i) U.hasQbar Z.U
    (fun j => U.lab (z j)) (fun j => Z.b j) (fun j => κ / Z.b j)
    Z.b_pos_real (fun j => div_pos hk (Z.b_pos_real j)) Z.tendsto_b_real
    (by simp only [Z.thermal_bt]; exact tendsto_const_nhds) (fun _ => Z.thermal_bt κ)
    (fun j => U.av_base (div_pos hk (Z.b_pos_real j)) (z j))

theorem population1234 (z : Z.Z v κ) :
    support1234 Z hk (Z.pr z) = Z.thermalLab hk z := rfl

variable (P₀ : Finset Nat.Primes) {p : Finset Sector} (S : ℝ) (B : Band) (h : ↥p → ℝ)

theorem common1234 (hu : U.Valid) (z : ∀ j, U.Ω v (κ / Z.b j)) (j : Z.I) :
    nominal1229 P₀ ((Z.coldLab v₀).lab j) (Z.b j) S B h =
    nominal1229 P₀ ((support1234 Z hk z).lab j) (Z.b j) S B h := by
  have he := UnivBose.μ_eq hu (Z.t_pos j) (div_pos hk (Z.b_pos_real j))
    (Z.cold v₀ j) (z j) ((Z.coldLab v₀).lab j) ((support1234 Z hk z).lab j) rfl rfl
  unfold nominal1229
  erw [he]
  rfl

theorem selected1234 (D₀ : PairData181)
    (Q : Gauss.Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)))
    (z : Q.Z v κ) (j : Q.I) :
    nominal1229 P₀ ((Q.coldLab v₀).lab j) (Q.b j) S B h =
    nominal1229 P₀ ((Q.thermalLab hk z).lab j) (Q.b j) S B h := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  exact common1234 Q v₀ hk P₀ S B h (valid196 (core196 D₀ _ _)) (Q.pr z) j


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.support1234
#print axioms Erdos366.Skeleton.Neutral.population1234
#print axioms Erdos366.Skeleton.Neutral.common1234
#print axioms Erdos366.Skeleton.Neutral.selected1234
