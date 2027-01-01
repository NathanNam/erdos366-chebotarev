import BN78Loss

namespace Erdos366.AgreeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
open Erdos366.JointGate Erdos366.VectorGate Erdos366.RawPacket Erdos366.QuotientTerm
open Erdos366.RecursiveGate Erdos366.GuardShift
open Erdos366.FreshGate (ambient)
variable {V β : Type} [Fintype V] [Fintype β] {n : V → ℕ} {d : β → V → ℕ}
    {tag : β → Sector} {s : Tree β Unit} {S : Shape} {J : Sector} {δ B h : ℝ}

def reserve (D : ℕ) (B : ℝ) := (1 / (2:ℝ)^D / 2) / B
def cutoff (D : ℕ) (B h : ℝ) := 2*h / reserve D B

theorem cut_bounds {D : ℕ} (hb : 1 ≤ B) (hh : 0 ≤ h)
    (tiny : allowance D δ ≤ reserve D B / 2) :
    0 ≤ cutoff D B h ∧ allowance D δ ≤ reserve D B ∧
    h ≤ (reserve D B - allowance D δ)*cutoff D B h := by
  have hp : 0 < reserve D B := by unfold reserve; positivity
  have hp' : 0 ≤ cutoff D B h := by unfold cutoff; positivity
  refine ⟨hp',by linarith,?_⟩
  have e : reserve D B * cutoff D B h = 2*h := by
    rw [cutoff,mul_div_cancel₀ _ hp.ne']
  linarith only [e,mul_le_mul_of_nonneg_right tiny hp']

omit [Fintype V] [Fintype β] in
theorem input_size (a : Aligned S δ J n tag d s) (top : ∀ v, (n v:ℝ) ≤ B)
    (b : β) (v : V) : (d b v:ℝ) ≤ B := by
  obtain ⟨_,_,_,idx⟩ := a.2.2.2 v
  exact (Nat.cast_le.mpr (counts idx b).1).trans (top v)

omit [Fintype V] in
theorem carry_limits (a : Aligned S δ J n tag d s)
    (hd : 0 < δ) (ht : δ ≤ threshold (levels S))
    (r : J = Erdos366.FreshGate.strip 0 (halfWidth δ) (by unfold halfWidth; positivity))
    (hn : ∀ v, 0 < n v) (hb : 1 ≤ B) (top : ∀ v, (n v:ℝ) ≤ B)
    (tiny : allowance (levels S) δ ≤ reserve (levels S) B / 2)
    (i : Slot n) :
    Erdos366.GateHeat.Limits s (share (fun b => d b i.1) (n i.1)) i.2.val (n i.1:ℝ)
      B (allowance (levels S) δ) (reserve (levels S) B) := by
  obtain ⟨l,f,w,idx⟩ := a.2.2.2 i.1
  have q := scales (levels S) hd ht
  have p : Facing δ (pivot J) J ∧ pivot J = 0 := by
    rw [r]
    exact ⟨(start q).1,(start q).2.1⟩
  have room : |pivot J| + space δ (plan l) ≤ reach (levels S)*δ := by
    rw [p.2,abs_zero,space,← shape_depth,f]
    unfold reach
    linarith
  have hp : 0 < B := by linarith
  have unit : 1/(2:ℝ)^levels S ≤ 1 := by
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have ru : reserve (levels S) B ≤ 1/B :=
    div_le_div_of_nonneg_right (by linarith only [unit]) hp.le
  refine ⟨by exact_mod_cast hn i.1,top _,share_pos idx (hn _),by exact_mod_cast i.2.isLt,
    ?_,?_,ru,?_⟩
  · have e := loss_le q p.1 room w idx (hn i.1)
    rwa [← shape_depth,f] at e
  · have e : 1/B ≤ 1 := div_le_one_of_le₀ hb hp.le
    linarith only [tiny,ru,e]
  · intro b
    have e := share_bound idx (hn i.1) b
    rw [← shape_depth,f] at e
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by norm_num)) hp.le
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact e

end
end Erdos366.AgreeGate
