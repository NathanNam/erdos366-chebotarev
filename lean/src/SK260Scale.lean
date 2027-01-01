import SK260Window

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


open PowerPrice Finset
open scoped Matrix.Norms.L2Operator BigOperators
variable {K X J : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)
open Asymptotic


omit [Fintype X] [Nonempty X] [Fintype J] [NumberField K] in
theorem fees260 (i : Fin 2) {μ κ q m : ℝ} (hμ : 0 < μ) (hk : 0 < κ)
    (hmass : (P.win i).cut.I.mass = μ)
    (hz : (κ / (P.base i).hi, κ / (P.base i).lo) = (q,q+m)) :
    let u := μ/κ
    0 < q ∧ 0 < m ∧ P.weight i = u*q + u*m ∧
      Sensor.ratio (P.base i) = u*q/(u*q + u*m) := by
  have h₁ := (P.base i).pos
  have h₂ := (P.base i).hi_pos
  have hq := (Prod.mk.inj hz).1
  have hqm := (Prod.mk.inj hz).2
  have hq' : 0 < q := hq ▸ div_pos hk h₂
  have hm : 0 < m := by
    have h := div_lt_div_of_pos_left hk h₁ (P.base i).lt
    rw [hq,hqm] at h
    linarith
  refine ⟨hq',hm,?_,?_⟩
  · rw [WindowPrice.Mux.weight,hmass,← mul_add,← hqm]
    field_simp
  · rw [Sensor.ratio,← mul_add,← hqm,← hq]
    field_simp

omit [Fintype X] [Nonempty X] [Fintype J] [NumberField K] in
theorem full260 (i : Fin 2) (h : (P.win i).cut.J = (P.win i).cut.I) :
    Fintype.card (P.Piece i) = 1 := by
  change Fintype.card ↥(P.win i).cut.parts = 1
  rw [Fintype.card_coe, Cut.parts_self _ h, Finset.card_singleton]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fees260
#print axioms Erdos366.Skeleton.Neutral.full260
