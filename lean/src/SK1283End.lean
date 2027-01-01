import SK1282End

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


open Finset WindowPrice Asymptotic ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 8500000
set_option maxRecDepth 85000
variable {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A] [CharZero A]
    {i : K →+* A} {U : Gauss.System i} (Z : Gauss.Zoom U)
    (v₀ : FinPlace K) {v : FinPlace K} {κ : ℝ} (hk : 0 < κ)

def fixed1283 (F : Type) [Field F] {X : Type} (D : Env X) (t : List (Full1180 X)) :
    Gauss.Trial F Empty X where
  env := D
  tap := view1180 t
  S := Empty
  idx _ := Unit
  site j := nomatch j
  coeff j := nomatch j
  sep _ _ h := sep1180 t h
  unit j := nomatch j
  integral j := nomatch j

theorem fixedCost1283 {F X : Type} [Field F] [Fintype X] [Nonempty X]
    (D : Env X) (t : List (Full1180 X)) (L : ScaledModel v κ) (B : Gauss.Arena F L.B) :
    (join1180 L.series D t).cost = mk L.U (fun k =>
      (fixed1283 F D t).price B (L.lab k.1).toPriceAt 0) := by
  rw [(realize1180 (L:=L.series) (A:=D) t).cost]
  apply congrArg (mk L.U)
  funext k
  have h : Body.tap (L.series.lab k) 0 id + Body.view (L.series.lab k) (view1180 t) =
      Body.view (L.series.lab k) (view1180 t) := by
    rw [Body.tap,← Body.view_sup,sup_eq_right.mpr (zero1180 t).copy_le]
  rw [h]
  have he : (univ : Finset (fixed1283 F D t).S) = ∅ := by
    exact Finset.eq_empty_of_forall_notMem fun j => nomatch j
  rw [Gauss.Trial.price,Gauss.Trial.body,he,sum_empty,add_zero]
  rfl

theorem fixedRead1283 {T : Test1162 K} [IsEmpty (Fin T.m)] {a : ℝ} (P : Page1181 T a)
    (L : ScaledModel v κ) (δ : Fin T.m → ℝ) :
    st (join1180 L.series P.env P.taps).cost =
      value1162 L T a δ + seed1180 a (A:=env1162 T) T.taps := by
  have h := P.allPrices L δ
  have hb : wins1181 T a L δ = ⊥ := by
    unfold wins1181
    rw [Finset.univ_eq_empty]
    rfl
  rw [hb,Read.comap_bot (.of_forall fun _ => P.localMap),sup_bot_eq] at h
  exact h

theorem fixedPrice1283 (hu : U.Valid) {T : Test1162 K} [IsEmpty (Fin T.m)] (a : ℝ)
    (z : Z.Z v κ) (δ : Fin T.m → ℝ) :
    value1162 (Z.coldLab v₀) T a 0 = value1162 (Z.thermalLab hk z) T a δ := by
  obtain ⟨P⟩ := page1181 T a
  let R := fixed1283 A P.env P.taps
  have he : Asymptotic.const (Z.coldLab v₀).U (U.coldPrice R 0) =
      (join1180 (Z.coldLab v₀).series P.env P.taps).cost := by
    rw [fixedCost1283 P.env P.taps (Z.coldLab v₀) U.arena, ← mk_const]
    apply mk_eq.mpr
    exact (Z.loss_cold hu v₀ (ν:=fun _ => Empty) (X:=fun _ => P.X)
      (fun _ => R) (fun _ => 0)).comp (Z.coldLab v₀).tendsto_fst
  have hw : Asymptotic.const (Z.thermalLab hk z).U (U.coldPrice R 0) =
      (join1180 (Z.thermalLab hk z).series P.env P.taps).cost := by
    rw [fixedCost1283 P.env P.taps (Z.thermalLab hk z) U.arena, ← mk_const]
    apply mk_eq.mpr
    exact (Z.loss_thermal hu hk z R (fun _ => 0)).comp (Z.thermalLab hk z).tendsto_fst
  apply add_right_cancel (b:=seed1180 a (A:=env1162 T) T.taps)
  rw [← fixedRead1283 P,← fixedRead1283 P,← he,← hw,st_const,st_const]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fixed1283
#print axioms Erdos366.Skeleton.Neutral.fixedCost1283
#print axioms Erdos366.Skeleton.Neutral.fixedRead1283
#print axioms Erdos366.Skeleton.Neutral.fixedPrice1283
