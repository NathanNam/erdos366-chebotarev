import SK172Whole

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

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

open WindowPrice

/-- Capacity of one list of marker windows, before the batch factor. -/
def markerList (T s : ℝ) (hs : 0 < s) (U : Labels E L) : ℝ :=
  ∑ z ∈ U, logSize (expanded d z.1 z.2.2 s hs G) * (a.tag z.1).mass * T

/-- A saving attached only to the active unprimed letters. -/
def markerCredit (K : ↥d.positiveMass → ℝ) (c : Alphabet d) : ℝ :=
  Sum.elim (Sum.elim K (fun _ => 0)) (fun _ => 0) c

theorem markerCredit_sum (K : ↥d.positiveMass → ℝ) :
    (∑ c, markerCredit d K c) = ∑ i, K i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [markerCredit, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]

private theorem mapReading {Ω X : Type} [Finite Ω] [Nonempty Ω] [Finite X] [Nonempty X]
    {A : Env Ω} {B : Env X} {f : X → Ω} (hf : B.Local A f)
    {t : Test E A} {u : ℝ} (h : (t.read Z).UB ⊥ (Asymptotic.const Z.U u)) :
    ((t.pull hf).read Z).UB ⊥ (Asymptotic.const Z.U u) := by
  rw [Test.read_pull]
  have hm : ∀ᶠ _ in (Z.U : Filter Z.ι), B.Local A f := .of_forall fun _ => hf
  have hc := Read.UB.comap (A := fun _ => A) (B := fun _ => B) (f := fun _ => f) hm h
  rw [Read.comap_bot hm] at hc
  exact hc

private theorem rescaleWindows (α : Fin a.A) (c : Alphabet d) (T s : ℝ) (hs : 0 < s)
    (U : Labels E L) (hG : 0 < G) :
    (windows d a α c ((G:ℝ)^300) s hs U).scale (T / (G:ℝ)^300) =
      windows d a α c T s hs U := by
  have hh : T / (G:ℝ)^300 * (G:ℝ)^300 = T := div_mul_cancel₀ _ (by positivity)
  simp only [windows, map_sum, Test.win, Test.scale_run, hh]

/-- The charge for a single coordinate after projection to the packet
space. All marker lists other than the one carrying the credit are
charged at their full capacities. -/
theorem coordinateCharge (T : ℝ) (K : ↥d.positiveMass → ℝ) (hT : 0 ≤ T) (hG : 0 < G)
    (α : Fin a.A) (c : Alphabet d)
    (h : ∀ i : ↥d.positiveMass,
      ((windows d a α (.inl (.inl i)) T a.κ₀ a.pos (a.current i)).read Z).UB ⊥
        (Asymptotic.const Z.U (∑ _j : Fin (batch G),
          (markerList d a T a.κ₀ a.pos (a.current i) - K i)))) :
    (((seenWindow d a α c).scale (T / (G:ℝ)^300)).read Z).UB ⊥
      (Asymptotic.const Z.U ((markerList d a T a.κ₀ a.pos (now d a c) +
        markerList d a T 1 one_pos (a.old α) - markerCredit d K c) * batch G)) := by
  have nowBound : ((windows d a α c T a.κ₀ a.pos (now d a c)).read Z).UB ⊥
      (Asymptotic.const Z.U (∑ _j : Fin (batch G),
        (markerList d a T a.κ₀ a.pos (now d a c) - markerCredit d K c))) := by
    rcases c with (i|j)|k
    · exact h i
    · simp only [markerCredit, Sum.elim_inl, Sum.elim_inr, sub_zero]
      exact wholeWindows d a α (.inl (.inr j)) T _ a.pos _ hT Z
    · simp only [markerCredit, Sum.elim_inr, sub_zero]
      exact wholeWindows d a α (.inr k) T _ a.pos _ hT Z
  have otherBound : ((windows d a α c T 1 one_pos (a.old α)).read Z).UB ⊥
      (Asymptotic.const Z.U (∑ _j : Fin (batch G), markerList d a T 1 one_pos (a.old α))) :=
    wholeWindows d a α c T 1 one_pos (a.old α) hT Z
  have both := nowBound.sup otherBound
  rw [← Test.read_add, sup_bot_eq, ← map_add, ← Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm (batch G:ℝ), sub_add_eq_add_sub] at both
  unfold seenWindow project
  erw [← Test.pull_scale, oneWindow, map_add, rescaleWindows d a α c T _ _ _ hG,
    rescaleWindows d a α c T _ _ _ hG]
  exact mapReading d p v a Z _ both

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markerList
#print axioms Erdos366.Skeleton.Neutral.markerCredit
#print axioms Erdos366.Skeleton.Neutral.markerCredit_sum
#print axioms Erdos366.Skeleton.Neutral.coordinateCharge
