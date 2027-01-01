import SK1014End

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


open Real Sensor Profile Finset Asymptotic
variable {N : ℕ} {θ S F B H : ℝ}
set_option maxHeartbeats 7000000
set_option maxRecDepth 33000

theorem choose1015 {t C : ℝ} (hf : 0 ≤ F) (hc : 0 ≤ C) (hs : 1 ≤ S)
    (ht : t ≤ C*S) (N : ℕ) :
    let θ := max t ((N:ℝ)*S + F)
    0 ≤ θ-t ∧ (N:ℝ)*S + F ≤ θ ∧ θ ≤ (C+N+F)*S ∧
    S^2 - (C+N+F)*S ≤ S^2+(θ-t) ∧
    (∀ k : Fin (N+1), clock967 θ S k = clock967 t S k + (θ-t)) ∧
    drop967 (N:=N) θ S (S^2+(θ-t)) = drop967 t S (S^2) := by
  intro θ
  have hp : 0 ≤ S := by linarith only [hs]
  have hn : 0 ≤ (N:ℝ)*S := by positivity
  have h₁ : 0 ≤ θ-t := sub_nonneg.mpr (le_max_left ..)
  refine ⟨h₁,le_max_right ..,max_le ?_ (shift969 hf hc hs ht N).1,?_ ,?_,?_⟩
  · linarith only [ht,hn,mul_nonneg hf hp]
  · exact le_trans (sub_le_self _ (by positivity)) (le_add_of_nonneg_right h₁)
  · intro k
    unfold clock967
    ring
  funext k
  cases k using Fin.cases with
  | zero => rw [first967,first967]; ring
  | succ j => rw [step967,step967]

theorem heights1015 {D : Type} (t θ F S : ℝ) (h : Fin N → D → ℝ) :
    (fun p : Fin (N+1) × D =>
      height961 (fun k i => h k i+(θ-t)) (bed967 θ S F) p.1 p.2) =
    (fun p : Fin (N+1) × D => height961 h (clock967 t S) p.1 p.2 + (θ-t)) := by
  funext p
  obtain ⟨k,i⟩ := p
  dsimp only [height961]
  cases k using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last,Fin.lastCases_last,bed967,ite_eq_left rfl,clock967,clock967]
    ring
  | cast k => rw [Fin.lastCases_castSucc,Fin.lastCases_castSucc]

theorem taps1015 {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X Y : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {R : Read C A} {g : ∀ j, X j → Y j} {r t : ℝ}
    (hg : Read.tap (up r) g ≤ R) (ht : 0 ≤ t) :
    Read.tap (up (r+t)) g ≤ R.raise t := by
  have he := Read.raise_mono ht hg
  rw [Read.raise_tap _ _ ht] at he
  rw [up_add]
  exact le_trans le_sup_right he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.choose1015
#print axioms Erdos366.Skeleton.Neutral.heights1015
#print axioms Erdos366.Skeleton.Neutral.taps1015
