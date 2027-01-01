import SK1163Binary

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

/-- Read the indicator together with the actual slot to recover the
zero-including Teichmüller slot. No injectivity of the numerical
alphabet is used. -/
theorem teich1163 (n : ℕ) {s h : ℝ} (hs : 0 ≤ s) :
    request L I (teichLabel L σ n) h s ≤
      request L I (slotLabel L σ n) h s ⊔ Read.tap (up h) (fun _ => indicator1163) := by
  let kill (i) (b : Bool) : L.R i := if b then 0 else 1
  have hr := request_mul (I:=I) (h:=h) (slotLabel L σ n)
    (fun i z => kill i (indicator1163 z)) hs (le_refl 0)
  have ht (i z) : slotLabel L σ n i z * kill i (indicator1163 z) =
      teichLabel L σ n i z := by
    by_cases hz : z = 0 <;> simp [slotLabel,teichLabel,teich,kill,indicator1163,hz]
  simp_rw [ht,add_zero] at hr
  exact hr.trans (sup_le_sup le_rfl (request_le_tap (fun _ => indicator1163) kill le_rfl))

/-- Prices 8004–8077 with the exact multiplicity and angular mass. -/
theorem slot1163 (n : ℕ) {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s ≤ testPrice L I (slotLabel L σ n) h s +
      (boseCost h (q p n * s) + h * I.mass * entropy1163 (1/q p n)) := by
  rw [add_comm (boseCost ..), ← add_assoc, ← sub_le_iff_le_add]
  refine (teich_bound L I σ n hh hs).trans ?_
  have bound := (((bitCost1163 L I (one_lt_q p n) hh.le).sup_left _).mono
    (teich1163 L I σ n hs.le) le_rfl).cost
  rwa [sup_bot_eq,cost_request _ _ _ _ hs,cost_request _ _ _ _ hs,← map_add,
    Asymptotic.const_le] at bound

abbrev label1163 (b : ℝ) (i : LocalModel.ι B) (z : letters996 P₀ b) :=
  L.red i (σ (symbol996 P₀ b A z))

/-- Prices 7989–8002. Split off the local prime. The product of all
other slots is invertible. For a singleton set it is the empty product. -/
theorem isolate1163 (hp : p ∈ P₀) (b h : ℝ) {s : ℝ} (hs : 0 < s) :
    testPrice L I (slotLabel L σ (index995 p b)) h s ≤
      testPrice L I (label1163 L σ P₀ b) h s := by
  let j : P₀ := ⟨p,hp⟩
  let X (k : P₀) := Fin (q k.val (index995 k.val b))
  let Y := (k : {k // k ≠ j}) → X k.val
  let split : X j × Y ≃ letters996 P₀ b := (Equiv.piSplitAt j X).symm
  let r (y : Y) := ∏ k, slot A (y k)
  have hu (y : Y) : IsOfFinOrder (r y) :=
    Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul)
      (by simp) (fun _ _ => slot_finOrder A _)
  have he (z) : symbol996 P₀ b A (split z) = slot A z.1 * r z.2 := by
    rw [symbol996,Fintype.prod_eq_mul_prod_subtype_ne _ j]
    have hz : ((split z) j, (fun k : {k // k ≠ j} => (split z) k.val)) = z :=
      (Equiv.piSplitAt j X).apply_symm_apply z
    exact congrArg (fun w => slot A w.1 * r w.2) hz
  rw [testPrice_equiv (fun _ => split) (.of_forall fun _ _ => rfl)]
  refine testPrice_recover hs (Y := fun _ => Y) (fun i y => L.red i (σ (r y)⁻¹)) ?_
  apply eventually_all.mpr
  intro z
  filter_upwards [eventually_root L σ (torsion997 P₀ b A (split z)),
    eventually_root L σ (inv_finOrder (hu z.2))] with i hv hi
  rw [label1163,slotLabel,← L.red_mul hv hi,← map_mul,he z,mul_assoc,
    mul_inv_cancel₀ (hu z.2).isUnit.ne_zero,mul_one]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.teich1163
#print axioms Erdos366.Skeleton.Neutral.slot1163
#print axioms Erdos366.Skeleton.Neutral.label1163
#print axioms Erdos366.Skeleton.Neutral.isolate1163
