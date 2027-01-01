import SK1439End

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Sensor
variable {n : ℕ} (k : Fin (n+1))
local notation "D" => labels1392 T Q

local notation "I₀" => interval1392 T Q
local notation "at₀" => letter1405 T Q
variable (B : labels1392 T Q → Band)

open Asymptotic
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    (a : ℝ) (δ : Fin T.m → ℝ) (g : Factor)
local notation "C" => change1433 T Q B

def stripMass1440 :=
  ∑ i, (T.w i).cut.J.mass * ((T.band i).len - ((C).band i).len)

theorem reading1440 [L.WindowLaws] (hb : ∀ i, B i ≤ I₀ i)
    {H : ℝ} (hH : 0 ≤ H)
    (hw : ∀ i, ∀ r ∈ T.band i, T.h i - a + ((T.w i).slope v κ + δ i)/r ≤ H) :
    raw1439 L C [] a δ g ≤ raw1439 L T [] a δ g ∧
    (raw1439 L T [] a δ g).UB (raw1439 L C [] a δ g)
      (Asymptotic.const L.U (stripMass1440 T Q B * (H/g.val))) := by
  have hs (i : Fin T.m) : ((C).band i).scale g.val g.property ≤
      (T.band i).scale g.val g.property := by
    intro r hr
    exact ((T.band i).mem_scale _ _).mpr
      (narrow1433 T Q B hb i ((((C).band i).mem_scale _ _).mp hr))
  constructor
  · refine sup_le_sup le_rfl (Finset.sup_le fun i hi => ?_)
    exact le_trans ((T.w i).read_mono_band L (hs i) (fun _ _ => le_rfl))
      (Finset.le_sup (f:=fun j => (T.w j).read L ((T.band j).scale g.val g.property)
        ((T.h j - a)/g.val) ((T.w j).slope v κ + δ j)) hi)
  · unfold stripMass1440
    rw [sum_mul,map_sum]
    refine Read.UB.sup_left (Read.ub_finset_sup fun i _ => ?_) _
    rw [mul_assoc, ← Band.len_scale (T.band i) g.val g.property,
      ← Band.len_scale ((C).band i) g.val g.property]
    refine strip1438 L (T.w i) (hs i) (div_nonneg hH g.property.le) ?_
    intro r hr
    have hu := div_le_div_of_nonneg_right
      (hw i _ (((T.band i).mem_scale g.val g.property).mp hr)) g.property.le
    rw [add_div,div_div_eq_mul_div,div_right_comm (_ * g.val) r g.val,
      mul_div_cancel_right₀ _ g.property.ne'] at hu
    exact hu

theorem loss1440 [L.WindowLaws] (hb : ∀ i, B i ≤ I₀ i)
    {H : ℝ} (hH : 0 ≤ H)
    (hw : ∀ i, ∀ r ∈ T.band i, T.h i - a + ((T.w i).slope v κ + δ i)/r ≤ H) :
    |reported1162 L T [] a δ g - reported1162 L C [] a δ g| ≤
      stripMass1440 T Q B * H := by
  obtain ⟨hm,he⟩ := reading1440 T Q B L a δ g hb hH hw
  have hl := Read.cost_mono hm
  have hu := he.cost
  have h₀ := standard1439 T L [] a δ g
  have h₁ := standard1439 C L [] a δ g
  have hlo := (Asymptotic.const_le (u:=L.U)).mp (h₁.le.trans (hl.trans h₀.ge))
  have hup : st (raw1439 L T [] a δ g).cost ≤
      st (raw1439 L C [] a δ g).cost + stripMass1440 T Q B * (H/g.val) := by
    rw [← Asymptotic.const_le (u:=L.U),map_add]
    exact h₀.le.trans (hu.trans (add_le_add h₁.ge le_rfl))
  change |g.val * st (raw1439 L T [] a δ g).cost -
      g.val * st (raw1439 L C [] a δ g).cost| ≤ _
  rw [← mul_sub,abs_of_nonneg (mul_nonneg g.property.le (sub_nonneg.mpr hlo))]
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hup) g.property.le).trans_eq ?_
  rw [mul_left_comm,mul_div_cancel₀ _ g.property.ne']


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stripMass1440
#print axioms Erdos366.Skeleton.Neutral.reading1440
#print axioms Erdos366.Skeleton.Neutral.loss1440
