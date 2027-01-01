import SK1163Slot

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


open Finset Real LocalModel LocalModel.BoseImpl Seed ProbeCalculus Profile
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 9000000
set_option maxRecDepth 60000
variable {B A : Type} [Field B] [CharZero B] [Field A] [CharZero A] [IsAlgClosed A]
    {p : Nat.Primes} (L : LocalModel B p) (I : Sector) (σ : A →+* B)
    (P₀ : Finset Nat.Primes)

/-- The increment for the all-powers leg is unchanged when moving
from the endpoints -T,T to 0,2T. The two drift terms cancel. -/
theorem centered1163 (T b : ℝ) (u : B) :
    increment1163 L I σ P₀ T b u =
    (Body.tap L.lab 0 id + (Leg.power L.lab
      (fun z => u * σ (symbol996 P₀ b A z))).atSite (up (2*T))).cost
        (Env.atom I (letters996 P₀ b)) := by
  let X := letters996 P₀ b
  let env := Env.atom I X
  let r := Body.tap L.lab 0 (id : X → X)
  let s := (Leg.power L.lab (fun z => u * σ (symbol996 P₀ b A z))).atSite (up (2*T))
  have h : r.Sep := Body.sep_tap _
  have hv := Costs.cost_shift env (h.add_right s) (up (-T))
  have hw := Costs.cost_shift env h (up (-T))
  have hz : r.cost env = 0 := Costs.cost_tap_zero _ _
  have hj : up (2*T) + up (-T) = up T := by rw [← up_add]; congr 1; ring
  rw [Body.add_shift] at hv
  simp only [r,s,Body.shift_tap,zero_add,Leg.shift_atSite,hj] at hv hw hz
  unfold increment1163
  dsimp only
  rw [hv,hw,hz]
  ring

/-- Prices 7978–87. Compare the literal power leg to the inner query
on the reduction, using the physical multiplier of score D/b. -/
theorem raw1163 {b D : ℝ} (hb : 0 < b) (hD : 0 < D)
    (T : ℝ) (u : B) (hu : L.av u = exp (-(D/b))) :
    increment1163 L I σ P₀ T b u =
      testPrice L I (label1163 L σ P₀ b) (2*T) (D/b) := by
  have hs := div_pos hD hb
  let x := fun z => σ (symbol996 P₀ b A z)
  have eq : (request L I (label1163 L σ P₀ b) (2*T) (D/b)).cost =
      Asymptotic.const (LocalModel.U B) (increment1163 L I σ P₀ T b u) := by
    rw [centered1163,← Asymptotic.mk_const]
    exact ((queryLaws L).realizes_read_ask (x := fun _ => x)
      (etype.and (eventually_all.mpr fun z =>
        eventually_root L σ (torsion997 P₀ b A z))) hu hs.le).cost
  rw [cost_request _ _ _ _ hs,Asymptotic.const_inj] at eq
  exact eq.symm

theorem integral1163 {b D : ℝ} (hb : 0 < b) (hD : 0 < D) (T : ℝ) :
    capacity1163 L I T D b = L.pot I (2*T) (D/b) := by
  have e := L.bose.cap_ask I 0 (2*T) hb hD
  rw [cap_ask_eq L I 0 (2*T) (div_pos hD hb),Asymptotic.const_inj] at e
  exact e.symm

theorem finite1163 (hp : p ∈ P₀) {T D b : ℝ}
    (hT : 0 < T) (hD : 0 < D) (hb : 0 < b) (u : B) (hu : L.av u = exp (-(D/b))) :
    let m := (size995 p b : ℝ)
    let gap := capacity1163 L I T D b - increment1163 L I σ P₀ T b u
    0 ≤ gap ∧ gap ≤ boseCost (2*T) (m*D/b) + 2*T*I.mass*entropy1163 (1/m) := by
  dsimp only
  rw [integral1163 L I hb hD,raw1163 L I σ P₀ hb hD T u hu]
  have hs := div_pos hD hb
  refine ⟨sub_nonneg.mpr (testPrice_le _ _ _ _ hs),sub_le_iff_le_add'.mpr ?_⟩
  rw [mul_div_assoc]
  exact (slot1163 L I σ (index995 p b) (by positivity : 0 < 2*T) hs).trans
    (add_le_add_left (isolate1163 L I σ P₀ hp b (2*T) hs) _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.centered1163
#print axioms Erdos366.Skeleton.Neutral.raw1163
#print axioms Erdos366.Skeleton.Neutral.integral1163
#print axioms Erdos366.Skeleton.Neutral.finite1163
