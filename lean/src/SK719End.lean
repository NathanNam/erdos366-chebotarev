import SK697End
import SK694End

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


open Gauss PowerPrice WindowPrice Erdos366.Chain
variable {I D : Type} [Fintype D] [DecidableEq D] {bs : List (Link I D)}
    {K X J F L : Type} [Field K] [Field F] [Field L] {A : Env X}
    (P : Mux K A J D bs.length) (b : ℝ) (R : Rig F (P.Assign b) P.Term)
    (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v) (σ : F →+* L)
    (z : Option (Var (P.Assign b) P.Term) → L)
    (hz : ∀ o ∈ unitSet302 (noise298 P b), v (z o) = 1)
set_option maxHeartbeats 7400000
set_option maxRecDepth 17000
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "ev₀" => ev331 U₀ σ z

include hv hz in
theorem direct719 (x : P.Assign b) (j : Fin (bs.length+1)) (i : D) :
    v (ev₀ (local333 P b R f₀ x i j)) ≤ 1 := by
  have h (u : P.Term i) : v (σ (R.coeff i u x)) ≤ 1 :=
    abv_le_one_of_isIntegral hv ((R.integral i u x).map σ.toIntAlgHom)
  simp only [local333,map_add,map_sum,map_mul,insert331,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C,Function.comp_apply]
  apply (hv _ _).trans
  refine max_le (h _) (sum694 v hv _ _ zero_le_one ?_)
  intro k _
  rw [map_mul,hz _ (member443 (mem432 P b i j k)),one_mul]
  exact h _

variable [CharZero F] [IsAlgClosed F] (a : K →+* F)

theorem reverse719 (x : P.Assign b) (j : Fin bs.length) (i : D) :
    reverse676 P b a x j.rev.val i = dual676 P b a x j i := by
  rw [reverse676,dite_eq_left j.rev.isLt]
  change dual676 P b a x j.rev.rev i = _
  rw [Fin.rev_rev]

include hv hz in
theorem companion719 (x : P.Assign b) (j : Fin bs.length) (i : D) :
    v (ev₀ (reverse676 P b a x j.rev.val i)) ≤ 1 := by
  rw [reverse719,dual676,map_add,map_mul,ev331,MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
  have h (y : F) (hy : IsIntegral ℤ y) : v (σ y) ≤ 1 :=
    abv_le_one_of_isIntegral hv (hy.map σ.toIntAlgHom)
  apply (hv _ _).trans
  refine max_le (h _ (((P.win i).x (x.1 (P.page i j))).prop.map a.toIntAlgHom)) ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.nonneg _) ?_).trans (h _ (inverse443 b F _))
  change v (z (index676 P b i j).val)⁻¹ ≤ 1
  rw [map_inv₀,hz _ (index676 P b i j).prop,inv_one]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.direct719
#print axioms Erdos366.Skeleton.Neutral.reverse719
#print axioms Erdos366.Skeleton.Neutral.companion719
