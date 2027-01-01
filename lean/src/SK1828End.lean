import SK1821End
import CP11Point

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


open Erdos366.LinearGate Erdos366.ReadingGate Erdos366.BaseChange Erdos366.DualGate
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate
omit [IsGalois ℚ E]
set_option maxHeartbeats 4200000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology


open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open Erdos366.MixedGate
open Erdos366.RemovalGate



open Erdos366.RegisterGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.DigitPrice
open Erdos366.MarkerGate Erdos366.JointCost
open Erdos366.ReturnGate Erdos366.JointCost Erdos366.SplitDigits
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
  {K β : Type} [Fintype K] [Fintype β] {G : ℕ}
  {R : List (Entry β E)} {M ε : ℝ} {c : β → ℝ} {m : β → Section1817 E}

theorem capacities1828 (K : Type) [Fintype K] (tag : β → Sector) (R₀ : K → List (Entry β E))
    (step : Step1821 v κ G R c ε M m) (top : ∀ r ∈ R, r.height = marker G)
    (η : ℝ) (period : ∀ l, ∀ g ∈ used R l,
      nominal R l g ≤ Real.log v.resPrime.val + η) :
    (∑ a, capacity (batch G) tag ε (R₀ a ++ R)) - (∑ a, capacity (batch G) tag ε (R₀ a)) ≤
    digitAmount K (batch G) tag (fun l => (m l).A) (marker G) +
      (Fintype.card K : ℝ) * batch G * marker G *
        ((∑ l, (tag l).mass * ((used R l).card * η)) +
          2*ε * (R.map fun r => (tag r.leaf).mass).sum) := by
  obtain ⟨sp,_,_,_,_,gen,_⟩ := step
  have sub : ∀ r ∈ R, r.aut ∈ used R r.leaf := by
    intro r hr
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,rfl⟩,rfl⟩
  have add (a : K) : capacity (batch G) tag ε (R₀ a ++ R) =
      capacity (batch G) tag ε (R₀ a) + capacity (batch G) tag ε R := by
    simp only [Erdos366.RegisterGate.capacity,List.map_append,List.sum_append]
  have sum : (∑ l, (tag l).mass * ∑ g ∈ used R l, nominal R l g) ≤
      (∑ l, (tag l).mass * Real.log (Fintype.card ((m l).A))) +
      (∑ l, (tag l).mass * ((used R l).card * η)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_add,card1817 sp (over v) _ _ (gen l),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (tag l).mass_pos.le
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := used R l) (fun g hg => period l g hg))
  simp only [add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    add_sub_cancel_left]
  rw [grouped tag (batch G) ε (used R) top sub]
  unfold digitAmount
  have h := mul_le_mul_of_nonneg_left sum
    (show 0 ≤ (Fintype.card K:ℝ) * batch G * marker G by unfold marker; positivity)
  linarith only [h]

theorem capacity_error1828 (K : Type) [Fintype K] (tag : β → Sector) (R₀ : K → List (Entry β E))
    (step : Step1821 v κ G R c ε M m) (top : ∀ r ∈ R, r.height = marker G)
    {η ω B : ℝ} (he : 0 ≤ ε) (hn : 0 ≤ η) (hw : 0 < ω) (hb : 0 ≤ B)
    (num : (R.length:ℝ) ≤ B*G) (wt : ∀ r ∈ R, (tag r.leaf).mass ≤ ω*B)
    (period : ∀ l, ∀ g ∈ used R l, nominal R l g ≤ Real.log v.resPrime.val + η) :
    (∑ a, capacity (batch G) tag ε (R₀ a ++ R)) - (∑ a, capacity (batch G) tag ε (R₀ a)) ≤
    digitAmount K (batch G) tag (fun l => (m l).A) (marker G) +
      ((Fintype.card K : ℝ) * batch G * ω) * (B^2 * G * marker G * (η+2*ε)) := by
  have co := capacities1828 K tag R₀ step top η period
  have agg := (by_length (fun r : Entry β E => (tag r.leaf).mass) R _ wt).trans
    (mul_le_mul_of_nonneg_right num (mul_nonneg hw.le hb))
  have first := mul_le_mul_of_nonneg_right ((distinct_le tag R).trans agg) hn
  rw [Finset.sum_mul] at first
  simp only [mul_assoc] at first
  have second := mul_le_mul_of_nonneg_left agg (show 0 ≤ 2*ε by positivity)
  refine co.trans (add_le_add le_rfl ?_)
  have hh := mul_le_mul_of_nonneg_left (add_le_add first second)
    (show 0 ≤ (Fintype.card K:ℝ) * batch G * marker G by unfold marker; positivity)
  simp only [mul_assoc] at hh ⊢
  exact hh.trans_eq (by ring)

theorem net1828 {α : Type} {u : Ultrafilter α}
    (tag : β → Sector) (R₀ : K → List (Entry β E)) (order : List K)
    (size : order.length = Fintype.card K)
    (step : Step1821 v κ G R c ε M m) (top : ∀ r ∈ R, r.height = marker G)
    {η ω B C : ℝ} {n : ℕ} (he : 0 ≤ ε) (hn : 0 ≤ η) (hw : 0 < ω) (hb : 0 ≤ B)
    (num : (R.length:ℝ) ≤ B*G) (wt : ∀ r ∈ R, (tag r.leaf).mass ≤ ω*B)
    (period : ∀ l, ∀ g ∈ used R l, nominal R l g ≤ Real.log v.resPrime.val + η)
    (growth : Growth n G v.resPrime.val ω tag ε R₀)
    {old new : Asymptotic u} {w w' : ℝ}
    (rep : old = Asymptotic.const u w) (rep' : new = Asymptotic.const u w')
    (pos : 0 < (Fintype.card K : ℝ) * batch G * ω) :
    let err := Asymptotic.const u ((Fintype.card K : ℝ) * 1 * (batch G:ℝ) * ω * (G:ℝ)^(-C))
    let unit := (Fintype.card K : ℝ) * batch G * ω
    old + Asymptotic.const u (digitAmount K (batch G) tag (fun l => (m l).A) (marker G)) ≤
      new + Asymptotic.const u (RestoreGate.charge v.resPrime.val G tag ε R₀ (order.flatMap R₀) order) + err + err →
    (w - ∑ a, capacity (batch G) tag ε (R₀ a)) / unit ≤
    (w' - ∑ a, capacity (batch G) tag ε (R₀ a ++ R)) / unit +
      ((G:ℝ)^(4*n) * Real.exp (-(G:ℝ)/2) + 2*(G:ℝ)^(-C) + B^2 * G * marker G * (η+2*ε)) := by
  intro err base compare
  have cap := capacity_error1828 K tag R₀ step top he hn hw hb num wt period
  have rest := charge_le v.resPrime.property hw he growth (order.flatMap R₀) order
  rw [size] at rest
  unfold err at compare
  rw [rep,rep',← map_add,← map_add,← map_add,← map_add,Asymptotic.const_le] at compare
  rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
  linarith only [cap,rest,compare]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.capacities1828
#print axioms Erdos366.Skeleton.Neutral.capacity_error1828
#print axioms Erdos366.Skeleton.Neutral.net1828
