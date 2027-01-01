import SK1193End
import SK1010End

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


open Finset WindowPrice Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy Page1181.fx Page1181.nx
set_option maxHeartbeats 12000000
set_option maxRecDepth 92000

theorem absorb1194 {Y : Type*} [SemilatticeSup Y] [OrderBot Y]
    {ι : Type} [Fintype ι] {t b : Y} (ht : t ≤ b) (x : ι → Y) :
    b ⊔ (t ⊔ univ.sup (fun i => t ⊔ x i)) = b ⊔ univ.sup x := by
  apply le_antisymm
  · refine sup_le le_sup_left (sup_le (ht.trans le_sup_left) (Finset.sup_le fun i hi => ?_))
    exact sup_le (ht.trans le_sup_left) ((Finset.le_sup (f:=x) hi).trans le_sup_right)
  · refine sup_le le_sup_left (Finset.sup_le fun i hi => le_sup_of_le_right ?_)
    exact le_sup_of_le_right (Finset.le_sup_of_le hi le_sup_right)

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {T : Test1162 K} {a : ℝ} (P₀ : Page1181 T a)
    (L : ScaledModel v κ) [L.WindowLaws] (δ : Fin T.m → ℝ)

def shifted1194 (b : ℝ) : Read L.series (fun _ => P₀.env) :=
  (join1180 L.series P₀.env P₀.taps).raise (a-b) ⊔
    (wins1181 T b L δ).comap (fun _ => P₀.pr)

theorem raise1194 {b : ℝ} (hb : b ≤ a) :
    shifted1194 P₀ L δ b =
    ((join1180 L.series P₀.env P₀.taps) ⊔
      ((wins1181 T a L δ).comap (fun _ => P₀.pr) : Read L.series (fun _ => P₀.env))).raise (a-b) := by
  have ht := sub_nonneg.mpr hb
  let q := fun i => ((T.w i).pull P₀.localMap).read L (T.band i) (T.h i - b)
    ((T.w i).slope v κ + δ i)
  rw [shifted1194,windows1181 T b L δ P₀.localMap,windows1181 T a L δ P₀.localMap,
    Read.raise_sup _ _ ht,Read.raise_finset_sup _ _ ht]
  have hw (i : Fin T.m) :
      (((T.w i).pull P₀.localMap).read L (T.band i) (T.h i - a)
        ((T.w i).slope v κ + δ i)).raise (a-b) =
      Read.raise ⊥ (a-b) ⊔ q i := by
    rw [Win.raise_read L _ ht,show T.h i - a + (a-b) = T.h i - b by ring]
  simp only [hw]
  exact (absorb1194 (Read.raise_mono ht bot_le) q).symm

theorem charge1194 {b : ℝ} (hb : b ≤ a) :
    st (shifted1194 P₀ L δ b).cost =
      value1162 L T a δ + seed1180 a (A:=env1162 T) T.taps + P₀.env.drift (up (a-b)) := by
  have ht := sub_nonneg.mpr hb
  rw [raise1194 P₀ L δ hb, Read.cost_raise _ ht,Read.cost_tap_drift ht,
    map_add,P₀.allPrices L δ, mk_const,st_const]

section
variable {ι : Type} {u : Ultrafilter ι} (C : Series u)
    {X : Type} [Fintype X] [Nonempty X] (A₀ : Env X)

theorem realize1194 (xs : List (Full1180 X)) {t : ℝ} (ht : 0 ≤ t) :
    ((join1180 C A₀ xs).raise t).Realizes
      (fun j => (Body.view (C.lab j) (view1180 xs)).shift (up t)) := by
  induction xs with
  | nil =>
    rw [join1180,Read.raise_bot ht]
    change Read.Realizes _ (fun j => (Body.tap (C.lab j) 0 id).shift (up t))
    simp only [Body.shift_tap,zero_add]
    exact Read.realizes_tap ..
  | cons x xs ih =>
    rw [join1180,Read.raise_sup _ _ ht,Read.raise_tap _ _ ht,sup_comm,
      ← sup_assoc,sup_eq_left.mpr (Read.raise_mono ht bot_le),sup_comm]
    simp only [view1180,Body.view_sup,Body.add_shift]
    change Read.Realizes _ (fun j => (Body.tap (C.lab j) x.site x.f).shift (up t) +
      (Body.view (C.lab j) (view1180 xs)).shift (up t))
    simp only [Body.shift_tap]
    exact (Read.realizes_tap ..).sup ih
end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.absorb1194
#print axioms Erdos366.Skeleton.Neutral.shifted1194
#print axioms Erdos366.Skeleton.Neutral.raise1194
#print axioms Erdos366.Skeleton.Neutral.charge1194
#print axioms Erdos366.Skeleton.Neutral.realize1194
