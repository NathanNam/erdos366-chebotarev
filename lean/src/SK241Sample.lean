import SK241Quad
import SK241Mixed
import SK226Signs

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


open Finset
open scoped BigOperators

/-- A shared signal coordinate in disjoint blocks carries exactly one
signed correlation. All other off-diagonal contributions vanish. -/
theorem sample241 {ν I J : Type} [Fintype I] [Fintype J] [Fintype (ν → Bool)]
    (u : I → ν) (v : J → ν) (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : ∀ i j, u i ≠ v j) (z : I → ℂ) (w : J → ℂ) (i : I) (j : J)
    (c : ℂ) (hc : ‖c‖ < 1) :
    let ξ := fun t : ν → Bool =>
      if t (u i) then -(if t (v j) then -c else c) else (if t (v j) then -c else c)
    let U := fun t : ν → Bool => ∑ l, if t (u l) then -z l else z l
    let V := fun t : ν → Bool => ∑ k, if t (v k) then -w k else w k
    (𝔼 t : ν → Bool, Erdos366.Change.Q !![(0:ℂ),ξ t;ξ t,0] ![U t,V t]) =
      ((∑ l, ‖z l‖^2) + (∑ k, ‖w k‖^2) - 2 * (star c * z i * w j).re)/(1-‖c‖^2) := by
  intro ξ U V
  have hx (t) : ‖ξ t‖ = ‖c‖ := by
    unfold ξ
    split <;> split <;> simp
  have eq (t) := pairQ241 (ξ t) (U t) (V t) ((hx t).trans_lt hc)
  simp_rw [eq,hx]
  rw [← expect_div,expect_sub_distrib,expect_add_distrib,← mul_expect]
  dsimp only [ξ,U,V]
  rw [diagonal226 u hu,diagonal226 v hv,mixed241 u v hu hv hd]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sample241
