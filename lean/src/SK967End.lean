import SK961End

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

def clock967 (θ S : ℝ) (k : Fin (N+1)) := θ - (k.val : ℝ)*S

def bed967 (θ S F : ℝ) (k : Fin (N+1)) :=
  clock967 θ S k - (if k = Fin.last N then 0 else F)

def drop967 (θ S H : ℝ) (k : Fin (N+1)) :=
  before961 (clock967 θ S) H k - clock967 θ S k

theorem first967 : drop967 (N:=N) θ S H 0 = H - θ := by
  simp only [drop967,before961,Fin.cases_zero,clock967,Fin.val_zero,
    Nat.cast_zero,zero_mul,sub_zero]

theorem step967 (k : Fin N) : drop967 θ S H k.succ = S := by
  rw [drop967,before961,Fin.cases_succ,clock967,clock967,Fin.val_castSucc,Fin.val_succ]
  push_cast
  ring

theorem gaps967 (hf : 0 ≤ F) (hb : F ≤ B) (k : Fin (N+1)) :
    |before961 (bed967 θ S F) H k - bed967 θ S F k - drop967 θ S H k| ≤ B := by
  have g (j : Fin (N+1)) : 0 ≤ clock967 θ S j - bed967 θ S F j ∧
      clock967 θ S j - bed967 θ S F j ≤ B := by
    unfold bed967
    rw [sub_sub_cancel]
    split
    · exact ⟨le_rfl,hf.trans hb⟩
    exact ⟨hf,hb⟩
  have e : 0 ≤ before961 (clock967 θ S) H k - before961 (bed967 θ S F) H k ∧
      before961 (clock967 θ S) H k - before961 (bed967 θ S F) H k ≤ B := by
    unfold before961
    cases k using Fin.cases with
    | zero => rw [Fin.cases_zero,Fin.cases_zero,sub_self]; exact ⟨le_rfl,hf.trans hb⟩
    | succ j => rw [Fin.cases_succ,Fin.cases_succ]; exact g _
  unfold drop967
  exact abs_le.mpr ⟨by linarith only [e.2,(g k).1],by linarith only [e.1,(g k).2]⟩

theorem margins967 (hf : 0 ≤ F) (hs : 0 ≤ S)
    (ht : (N : ℝ)*S+F ≤ θ) (hh : θ+S ≤ H) :
    (∀ k : Fin (N+1), 0 ≤ bed967 θ S F k) ∧
      (∀ k : Fin (N+1), S ≤ drop967 θ S H k) := by
  constructor
  · intro k
    have hk : (k.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    unfold bed967 clock967
    have h := mul_le_mul_of_nonneg_right hk hs
    split <;> linarith only [h,ht,hf]
  intro k
  cases k using Fin.cases with
  | zero => rw [first967]; linarith only [hh]
  | succ j => exact (step967 j).ge

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clock967
#print axioms Erdos366.Skeleton.Neutral.bed967
#print axioms Erdos366.Skeleton.Neutral.drop967
#print axioms Erdos366.Skeleton.Neutral.first967
#print axioms Erdos366.Skeleton.Neutral.step967
#print axioms Erdos366.Skeleton.Neutral.gaps967
#print axioms Erdos366.Skeleton.Neutral.margins967
