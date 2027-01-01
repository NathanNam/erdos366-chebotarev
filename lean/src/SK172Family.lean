import SK172Fine
import SK172Win
import SK172Margin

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

open Erdos366.Scalar
open OAI.NumberTheory.Beal.WindowPrice

variable {β : Type} [Fintype β]
  (B : β → Band) (σ : β → Gal(E/ℚ))
  (h : Pieces (v := v.val) (reportBands v.val.resPrime B) σ)

omit [Fintype β] in
private theorem oneInJet {κ : ℝ} (W : ScaledModel v.val κ) (I : Sector)
    (k r : ℕ) (H : ℝ) (j : β) (U : List β) (hj : j ∈ U) :
    Erdos366.Rho.arithmetic W I (Erdos366.SplitDigits.incl v.val) (σ j)
      0 1 k r (Erdos366.Cells.depth (B j) H) ≤
    jet W I (reportBands v.val.resPrime B) (Erdos366.SplitDigits.incl v.val)
      σ (fun _ => 1) k r 0 U H := by
  unfold jet
  induction U with
  | nil => simp at hj
  | cons i U ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_sup_right
    · exact (ih hj).trans le_sup_left

/-- For every enlargement of a nominal family of order-one markers,
only the log lengths increase. The entire contact saving is retained. -/
theorem familyCost :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : ℝ} (W : ScaledModel v.val κ) (I : Sector) (hκ : 0 < κ)
      {X : Type} [Finite X] [Nonempty X] {A : Env X} (w : X → 𝓞 E) (hw : A.Typed I w)
      (D : β → Band), (∀ j, (B j).scale κ hκ ≤ D j) → ∀ H : ℝ, C < H →
    ((∑ j : β, Test.win (Win.marker (A := A) I
      (fun z => RingOfIntegers.mapRingHom (σ j).toRingHom (w z))
      (fun _ _ he => congrArg (RingOfIntegers.mapRingHom (σ j).toRingHom) (hw he)))
      (D j) H).read W).UB ⊥
      (Asymptotic.const W.U ((∑ j, logSize (D j) * I.mass * H) -
        I.mass * contacts (v := v.val) (reportBands v.val.resPrime B)
          (Erdos366.SplitDigits.incl v.val) σ (fun _ => 1) h)) := by
  obtain ⟨C,hC,hc⟩ := nominalFine p v B σ h
  refine ⟨C,hC,?_⟩
  intro κ W I hκ X _ _ A w hw D hD H hH
  obtain ⟨k,r,hk,hr,ht,he⟩ := hc W I hκ H hH
  let U := (Finset.univ : Finset β).toList
  let J := jet W I (reportBands v.val.resPrime B) (Erdos366.SplitDigits.incl v.val)
      σ (fun _ => 1) k r 0 U H
  have hj := jet_floor W I (reportBands v.val.resPrime B) (Erdos366.SplitDigits.incl v.val)
      σ (fun _ => 1) k r 0 U H
  have tty : ∀ᶠ _ in (W.U : Filter W.ι), A.Typed I
      (fun z => modO (v.val.resPrime.val^k) (w z)) :=
    .of_forall fun _ => hw.post (modO _)
  have hjp := Probe.read_ub_bot (A := fun _ => A) tty J
  rw [← up_zero, Probe.defect_tap_right hj, he] at hjp
  rw [Test.read_sum]
  let u := (fun j => Asymptotic.const W.U (I.mass * ((logSize (D j) - logSize (B j)) * H)))
  refine ((chargeSum W (e := u) (fun j => ?_)).trans hjp).weaken ?_
  · let f := RingOfIntegers.mapRingHom (σ j).toRingHom
    have hM := markerMargin W I (fun z => f (w z)) (A := A)
      (fun _ _ e => congrArg f (hw e)) _ _ (hD j) H (hC.trans hH).le
    have hz : logSize ((B j).scale κ hκ) = logSize (B j) := Band.len_scale ..
    rw [hz] at hM
    refine hM.mono le_rfl ((windowFirst W I w hw (σ j) (B j) hκ
        (hC.trans hH).le hk le_rfl hr (ht j)).trans ?_)
    exact Probe.read_mono (A := fun _ => A) tty
      (oneInJet p v B σ W I k r H j U (Finset.mem_toList.mpr (Finset.mem_univ j)))
  · unfold u
    rw [← map_sum, ← map_add, Asymptotic.const_le]
    simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
    exact le_of_eq (by ring)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.familyCost
